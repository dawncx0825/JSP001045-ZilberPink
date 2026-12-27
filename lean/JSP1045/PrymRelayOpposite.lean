import JSP1045.PrymDivOpenExact
import JSP1045.PrymRelayWeight
import JSP1045.PrymRelayPre

/-! Recover the converse weight conditions on arbitrary complex
linear combinations of graph columns. -/
noncomputable section
set_option maxHeartbeats 410000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory SFT Module
open OAI.NumberTheory.Transcendence Cell Groups Geo PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open BettiFrame Central Matrix Function
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
local notation "η" => algebraMap ℚ ℂ

private theorem read_opposite {A B : Type} [CommRing A] [CommRing B]
    {P : SNC A} {D : SchFT A} [Smooth D.π] [IsProjective D.π] {j : D ⟶ P.U}
    {Y : Cell (SchFT B)} {σ : A →+* B} {x : (Sp B).pt ℂ} {y : (Sp A).pt ℂ}
    {f : Cell.Along Y (pair j) (Sp.map σ)} (h : f.IsCart) (e : (Sp.map σ).pt x = y)
    {n : Type} [Fintype n] [DecidableEq n]
    (b : Basis n ℚ (Y.HB x ℚ 1)) {M : MHS n} (m : FitsMHS _ b M) 
    {r d : Type} [Fintype r] [DecidableEq r] [Fintype d] [DecidableEq d]
    (P₀ : Matrix r r ℚ) (I₀ : Matrix r d ℚ) (J₀ : Matrix n d ℚ)
    (test : ∀ w,
      let z := forgetB y ℚ 1 j ((h.pullBEquiv ℚ 1 e).symm (b.equivFun.symm (J₀ *ᵥ w)))
      (z = 0 → I₀ *ᵥ w ∈ P₀.mulVecLin.range) ∧
      (z ∈ (pullB y ℚ 1 (singleMap P.j)).range → P₀ *ᵥ (I₀ *ᵥ w) = 0)) :
    (∀ w, J₀.map η *ᵥ w ∈ M.W 0 → I₀.map η *ᵥ w ∈ (P₀.map η).mulVecLin.range) ∧
    (∀ w, J₀.map η *ᵥ w ∈ M.W 1 → P₀.map η *ᵥ (I₀.map η *ᵥ w) = 0) := by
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
  exact Graph.opposite P j t c hu P₀ I₀ J₀ (fun w => (test w).1) (fun w => (test w).2)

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
theorem open_opposite (dim : ∀ x, X.U.π.rdim x = 1) (s : T.Mark)
    {n d : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
    (P : Matrix n n ℚ) (I₀ : Matrix n d ℚ) (J₀ : Matrix l d ℚ)
    (test : ∀ w, let y := F.targetMap (u.comp p) (T.loc s)
                 let v := forgetB y ℚ 1 (glue E F.regular) (openCoord u p E ht k s (J₀ *ᵥ w))
                 (v = 0 → I₀ *ᵥ w ∈ P.mulVecLin.range) ∧
                 (v ∈ (pullB y ℚ 1 (singleMap F.Z.j)).range → P *ᵥ (I₀ *ᵥ w) = 0)) :
    (∀ w, J₀.map η *ᵥ w ∈ ((Q.pull p).fiber s).W 0 → I₀.map η *ᵥ w ∈ (P.map η).mulVecLin.range) ∧
    (∀ w, J₀.map η *ᵥ w ∈ ((Q.pull p).fiber s).W 1 → P.map η *ᵥ (I₀.map η *ᵥ w) = 0) := by
  obtain ⟨et,pr⟩ := F.projective_nodes dim E
  exact read_opposite (P := F.Z) (Cell.Along.isCart_pairCart ht)
    (FaceFrame.reverseAt p (seat_comp u p) s) (k.b (p.lift s))
    (fr.toDefinesRail.mhs (p.lift s)) P I₀ J₀ test


include fr in
theorem certify [Current] (dim : ∀ x, X.U.π.rdim x = 1)
    {S U : Hall} {X₀ : CurveInduction S} {o : Hom U X₀.Y.H}
    {zz : o.ψ X₀.t = 0} {s : U.Mark} {n : Type} [Fintype n] [DecidableEq n]
    (V : Coeff (Lattice.Chart.H X₀) n) (a : Bank.Arc X₀ o zz (U.loc s))
    (W : Panel 2 U l) (y : T.Mark) (fw : W.fiber s = (Q.pull p).fiber y)
    (P : Matrix n n ℚ) (G : (n → ℚ) → (l → ℚ) → Prop)
    (pos : (V.tr _ _ a.inertia).val = 1 + P.map (algebraMap ℚ ℚ_[2]))
    (sq : P * P = 0)
    (cols : ∃ (d : ℕ) (i : Matrix n (Fin d) ℚ) (j : Matrix l (Fin d) ℚ),
      Function.Injective i.mulVec ∧ Function.Surjective j.mulVec ∧ P.mulVecLin.ker ≤ i.mulVecLin.range ∧
      ∀ v w, G v w ↔ ∃ x, i *ᵥ x = v ∧ j *ᵥ x = w)
    (test : ∀ z w, G z w →
      let x := F.targetMap (u.comp p) (T.loc y)
      let t := forgetB x ℚ 1 (glue E F.regular) (openCoord u p E ht k y w)
      G (P *ᵥ z) 0 ∧ (z ∈ P.mulVecLin.range ↔ t = 0) ∧
        (P *ᵥ z = 0 ↔ t ∈ (pullB x ℚ 1 (singleMap F.Z.j)).range)) :
    ∃ (d : ℕ) (i : Matrix n (Fin d) ℚ) (j : Matrix l (Fin d) ℚ),
      Graph.Certified V a W P i j G := by
  obtain ⟨lo,hi,aw⟩ := open_weights u p E ht fr dim y
  rw [← fw] at lo hi aw
  have weights (z w) (h : G z w) :
      (z ∈ P.mulVecLin.range → η ∘ w ∈ (W.fiber s).W 0) ∧
      (P *ᵥ z = 0 → η ∘ w ∈ (W.fiber s).W 1) :=
    ⟨fun hz => (aw w).1 ((test z w h).2.1.mp hz),fun hz => (aw w).2 ((test z w h).2.2.mp hz)⟩
  obtain ⟨d,I,J,pt,sur,col⟩ := Graph.prePoint_of_graph (V := V) (a := a) (M := W) (P := P)
    (G := G) sq pos cols (fun z w h => (test z w h).1) lo hi weights
  have op := open_opposite u p E ht fr dim y P I J (fun x => by
    have h := (test _ _ ((col _ _).mpr ⟨x,rfl,rfl⟩)).2
    exact ⟨h.1.mpr,h.2.mpr⟩)
  rw [← fw] at op
  exact ⟨d,I,J,⟨pt,sur,col,op.1,op.2⟩⟩

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.certify
#print axioms JSP1045.Prym.NodeOrbit.Star.open_opposite
