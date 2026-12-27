import JSP1045.PrymDivGraphMark
import JSP1045.PrymNearOpenMark
import JSP1045.MarkSound
import JSP1045.MarkRealization

/-! Hodge bounds and weights in the coordinates used by the open
specialization. Only existence of the fiber MHS and compatibility
under pullback are needed to descend the two weight tests. -/
noncomputable section
set_option maxHeartbeats 410000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory SFT Module
open OAI.NumberTheory.Transcendence Cell Groups Geo PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open BettiFrame Central
local notation "η" => algebraMap ℚ ℂ

private theorem read_weight {A B : Type} [CommRing A] [CommRing B]
    {P : SNC A} {D : SchFT A} [Smooth D.π] [IsProjective D.π] {j : D ⟶ P.U}
    {Y : Cell (SchFT B)} {σ : A →+* B} {x : (Sp B).pt ℂ} {y : (Sp A).pt ℂ}
    {f : Cell.Along Y (pair j) (Sp.map σ)} (h : f.IsCart) (e : (Sp.map σ).pt x = y)
    {n : Type} [Fintype n] [DecidableEq n]
    (b : Basis n ℚ (Y.HB x ℚ 1)) {M : MHS n} (m : FitsMHS _ b M) (w : n → ℚ) :
    let z := forgetB y ℚ 1 j ((h.pullBEquiv ℚ 1 e).symm (b.equivFun.symm w))
    (z = 0 → η ∘ w ∈ M.W 0) ∧
    (z ∈ (pullB y ℚ 1 (singleMap P.j)).range → η ∘ w ∈ M.W 1) := by
  let := inputMixed
  let := inputFrame
  obtain ⟨t,rfl⟩ : ∃ t, Sp.pt t = y := ⟨_,Sp.pt_toRingHom y⟩
  obtain ⟨s,rfl⟩ : ∃ s, Sp.pt s = x := ⟨_,Sp.pt_toRingHom x⟩
  let c := b.map (h.pullBEquiv ℚ 1 e).symm
  obtain ⟨U,hu⟩ := BettiFrame.Family.fits_basis t c
  have a : FitsMHS _ b U := hu.pull h e (fun r => by
    unfold c
    rw [Basis.map_apply]
    exact (h.pullBEquiv ℚ 1 e).apply_symm_apply _)
  have ew : M.W = U.W := by
    let g := hol_pt_comp (RingHom.id_comp s)
    let p := Y.isCart_bc (Sp.map s)
    exact funext fun i => ((m (.id ℂ) _ g p).1 i).trans ((a (.id ℂ) _ g p).1 i).symm
  rw [ew]
  exact Graph.ordinary_weight P j t c hu w

variable {K T J : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    (u : Pass J F.a.J) (p : Pass T J) (E : F.Split)
    {Y : SNC J.A} {D : SchFT J.A} {i : D ⟶ Y.U}
    {r : Cart (Sp.map u.ψ) Y.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {l : Type} [Fintype l] [DecidableEq l] {Q : Panel 2 J l}
    {k : Marking J l (Cell.pair i) 1} {b : Basis l J.A ((Cell.pair i).HN 1)}
    (fr : k.DefinesPeriodFrame b Q)

include fr in
theorem open_weights (dim : ∀ x, X.U.π.rdim x = 1) (s : T.Mark) :
    ((Q.pull p).fiber s).F 0 = ⊤ ∧ ((Q.pull p).fiber s).F 2 = ⊥ ∧
    ∀ w, let y := F.targetMap (u.comp p) (T.loc s)
         let v := forgetB y ℚ 1 (glue E F.regular) (openCoord u p E ht k s w)
         (v = 0 → η ∘ w ∈ ((Q.pull p).fiber s).W 0) ∧
         (v ∈ (pullB y ℚ 1 (singleMap F.Z.j)).range → η ∘ w ∈ ((Q.pull p).fiber s).W 1) := by
  let := inputMixed
  have hd : ∀ a, 0 ≤ (Cell.pair i).deg a := by
    rintro (a|a)
    · exact zero_le_one
    · exact le_rfl
  have e := BettiFrame.Family.first_bounds (V := Q) fr.toDefinesRail hd (p.lift s)
  refine ⟨(e 0).1 le_rfl,(e 2).2 (by decide),fun w => ?_⟩
  obtain ⟨et,pr⟩ := F.projective_nodes dim E
  exact read_weight (P := F.Z) (Cell.Along.isCart_pairCart ht)
    (FaceFrame.reverseAt p (seat_comp u p) s) (k.b (p.lift s))
    (fr.toDefinesRail.mhs (p.lift s)) w

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.open_weights
