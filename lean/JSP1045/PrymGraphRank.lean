import JSP1045.PrymGraphSize
import JSP1045.PrymGraphOpenMap
import JSP1045.PrymNormalizeExact

/-! Compute the rank of any rational column presentation of the
observed graph on the open family. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Matrix Filter _root_.Topology Module
open OAI.NumberTheory.Transcendence Betti Cell
open Near Near.Corners Near.Corners.Comparison

variable {S : Scheme.{0}} {X Y : SFT S} {L : Y.X.Line} {a : Y.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (i : X ⟶ Y)
    (E : DoubleCover (i.hom.lineMap L) ((i.hom.rawMap a)^2))
    {j : total (X := X) E (ha.pull i.hom) ⟶ total (X := Y) D ha}
    (h : Over D ha i.hom E j.hom) (s : S.pt ℂ)
    {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {P N : Set M} {V : Set ℂ}
    (k : (total (X := Y) D ha).pt s ≃ₜ fiber p 0)
    (g : (total (X := X) E (ha.pull i.hom)).pt s ≃ₜ punct p P)
    (comm : ∀ v, (g v).val = (k (j.an s v)).val)
    (e : ∀ x, p (d x) = p x)
    (deck : ∀ z, k ((switch D ha).an s z) = onLevel (U := {(0:ℂ)}) d e (k z))
    {m n r : Type} [Fintype m] [Fintype n] [Fintype r]

include h comm deck in
theorem graph_dimension [Smooth Y.π] [IsOpenImmersion i.hom]
    [DiscreteTopology ((nodes (X := Y) D ha).pt s)] (dim : ∀ x, Y.π.rdim x = 1)
    (nod : Nodal p N) (iv : Involutive d) (sw : ∀ x ∈ N, SwapChart p d x)
    (two : TwoComponents p) (hv : V ∈ 𝓝 (0:ℂ)) (C : Corners p d P N)
    (θ : (n → ℚ) ≃ₗ[ℚ] (pair (glue E (ha.pull i.hom))).HB s ℚ 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (B : C.Comparison V ε)
      (u : (m → ℚ) ≃ₗ[ℚ] minusSpace d e ε) (A : Matrix m r ℚ) (R : Matrix n r ℚ),
      Function.Injective A.mulVec → Function.Surjective R.mulVec →
      (∀ v w, B.Rel (u v).val (moved E (ha.pull i.hom) s g (θ w)) ↔
        ∃ t, A *ᵥ t = v ∧ R *ᵥ t = w) →
      Fintype.card r + finrank ℚ (LinearMap.ker (forgetB s ℚ 1 (glue E (ha.pull i.hom)))) =
        Fintype.card n + finrank ℚ (LinearMap.ker (forgetB s ℚ 1 (glue D ha))) := by
  obtain ⟨l,im,pull⟩ := open_restriction D ha i E (j := j) h s
  filter_upwards [graph_bounds D ha s k e deck dim nod iv sw two hv C] with ε exactness
  intro B u A R inj sur eq
  obtain ⟨mono,_,_,_,ker⟩ := exactness B
  let F := specializeMinus D ha s k e deck B
  let L₁ := u.toLinearMap.comp A.mulVecLin
  let L₂ := θ.toLinearMap.comp R.mulVecLin
  have hx (z) : B.Rel (F z).val (moved E (ha.pull i.hom) s g (l z)) := by
    rw [← puncture_into D ha i E (j := j) s k g comm z (l z) (pull z)]
    exact B.embed_puncture _
  have cover (z) : ∃ t, L₁ t = F z ∧ L₂ t = l z := by
    obtain ⟨v,hv⟩ := u.surjective (F z)
    obtain ⟨w,hw⟩ := θ.surjective (l z)
    obtain ⟨t,ht,ht'⟩ := (eq v w).mp (by rw [hv,hw];exact hx z)
    exact ⟨t,(congrArg u ht).trans hv,(congrArg θ ht').trans hw⟩
  have mono₁ : Function.Injective L₁ := u.injective.comp inj
  have onto : Function.Surjective L₂ := θ.surjective.comp sur
  haveI := FiniteDimensional.of_injective u.symm.toLinearMap u.symm.injective
  rw [← finrank_pi ℚ,← finrank_pi ℚ,θ.finrank_eq]
  refine graph_size L₁ L₂ mono₁ onto F l mono _ _ im (fun z _ => cover z) ?_
  intro t ht
  have z := (eq (A *ᵥ t) (R *ᵥ t)).mpr ⟨t,rfl,rfl⟩
  obtain ⟨m,hz⟩ := (B.rel_iff iv e _ _).mp z
  change θ (R *ᵥ t) = 0 at ht
  rw [ht,map_zero] at hz
  exact ker ⟨L₁ t,m⟩ hz

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.graph_dimension
