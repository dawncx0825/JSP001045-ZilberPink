import JSP1045.PrymOpenBounds

/-! A basis for the domain of the open comparison gives a rational
pair of matrices with injective and surjective projections. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Near
open Matrix Function Module
variable {m n : Type} [Fintype m] [Fintype n]

def PairGraph (g : (m → ℚ) → (n → ℚ) → Prop) : Prop :=
  ∃ (d : ℕ) (i : Matrix m (Fin d) ℚ) (j : Matrix n (Fin d) ℚ),
    Injective i.mulVec ∧ Surjective j.mulVec ∧
    ∀ v w, g v w ↔ ∃ x, i *ᵥ x = v ∧ j *ᵥ x = w

theorem PairGraph.of_function {g : (m → ℚ) → (n → ℚ) → Prop}
    {U : Submodule ℚ (m → ℚ)}
    (b : U →ₗ[ℚ] (n → ℚ)) (epi : Surjective b)
    (eq : ∀ v w, g v w ↔ ∃ x : U, x.val = v ∧ b x = w) : PairGraph g := by
  classical
  obtain ⟨d,i,mono,e⟩ := rational_columns U
  let f := i.mulVecLin.codRestrict U (fun x => by rw [← e]; exact ⟨x,rfl⟩)
  have sur : Surjective f := by
    intro x
    have h := e.ge x.prop
    obtain ⟨y,hy⟩ := h
    exact ⟨y,Subtype.ext hy⟩
  let u := LinearMap.toMatrix' (b.comp f)
  have val (x) : u *ᵥ x = b (f x) := LinearMap.toMatrix'_mulVec _ _
  have col : ∀ v w, g v w ↔ ∃ x, i *ᵥ x = v ∧ u *ᵥ x = w := by
    intro v w
    rw [eq]
    constructor
    · rintro ⟨y,rfl,rfl⟩
      obtain ⟨x,rfl⟩ := sur y
      exact ⟨x,rfl,val x⟩
    · rintro ⟨x,rfl,rfl⟩
      exact ⟨f x,rfl,(val x).symm⟩
  refine ⟨d,i,u,mono,?_,col⟩
  intro w
  obtain ⟨x,hx⟩ := (epi.comp sur) w
  exact ⟨x,(val x).trans hx⟩

end JSP1045.Prym.Near

namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Matrix Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti Cell Groups
open Near Near.Corners Near.Corners.Comparison

variable {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {P N : Set M} {V : Set ℂ} {ε : ℝ} {C : Corners p d P N}
    (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    {m n : Type} [Fintype m] [Fintype n]
    {S : Scheme.{0}} {Y : SFT S} {U : Y.X.Line} {b : Y.X.Raw}
    (E : DoubleCover U (b^2)) (hb : U.Reg b) (y : S.pt ℂ)
    (h : (total E hb).pt y ≃ₜ punct p P)
    (deck' : ∀ z, (h ((switch E hb).an y z)).val = d (h z).val)
    (θ : (n → ℚ) ≃ₗ[ℚ] (pair (glue E hb)).HB y ℚ 1)

include hd deck' in
theorem paired (B : C.Comparison V ε) (u : (m → ℚ) ≃ₗ[ℚ] minusSpace d e ε)
    {g : (m → ℚ) → (n → ℚ) → Prop}
    (eq : ∀ v w, g v w ↔ B.Rel (u v).val (moved E hb y h (θ w))) : PairGraph g := by
  let j' := (moved E hb y h).comp θ.toLinearMap
  obtain ⟨inj,im⟩ := moved_spec E hb y h (C.switch hd e) (fun z => Subtype.ext (deck' z))
  have im' (x) : x ∈ Set.range j' ↔ C.tau hd e x = -x := by
    rw [← show x ∈ Set.range (moved E hb y h) ↔ C.tau hd e x = -x from im x]
    exact ⟨fun ⟨w,hw⟩ => ⟨θ w,hw⟩,fun ⟨w,hw⟩ =>
      ⟨θ.symm w,by rw [LinearMap.comp_apply,LinearEquiv.coe_coe,θ.apply_symm_apply];exact hw⟩⟩
  obtain ⟨f,sur,col⟩ := B.graph_function hd e u j' (inj.comp θ.injective) im' eq
  exact PairGraph.of_function f sur col

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.paired
