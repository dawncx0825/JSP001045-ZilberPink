import JSP1045.PrymSpanCoordinates
import JSP1045.PrymGraphReturn

/-! Recover a rational matrix for the compact comparison at a new
mark, along with all columns of the graph part. The equality of
relations is sufficient, so no choice of paths enters the algebra. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Near
open Matrix Function Module
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L

variable {m n k : Type} [Fintype n] [Fintype k]
    {E W Y : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup Y] [Module ℚ Y]
    (u : (m → ℚ) ≃ₗ[ℚ] E) (η : (n → ℚ) ≃ₗ[ℚ] W)
    (i : W →ₗ[ℚ] E) (f : W →ₗ[ℚ] Y) (j : Matrix m n L)
    (γ : Matrix n k ℚ)

lemma rational_graph {g : (m → ℚ) → (n → ℚ) → Prop}
    (eq : ∀ v w, g v w ↔ i (η w) = u v)
    (sp : ∀ v w, (v,w) ∈ spanGraph g ↔ j *ᵥ w = v) :
    ∃ b : Matrix m n ℚ, b.map ρ = j ∧ ∀ w, u (b *ᵥ w) = i (η w) := by
  classical
  let b := LinearMap.toMatrix' (u.symm.toLinearMap.comp (i.comp η.toLinearMap))
  have real (w) : u (b *ᵥ w) = i (η w) := by
    unfold b
    rw [LinearMap.toMatrix'_mulVec]
    exact u.apply_symm_apply _
  refine ⟨b,?_,real⟩
  apply ext_of_mulVec_single
  intro r
  let x : n → ℚ := Pi.single r 1
  have e : ρ ∘ x = Pi.single r 1 := by
    ext t
    simp [x,Pi.single_apply,apply_ite]
  have m : (ρ ∘ (b *ᵥ x),ρ ∘ x) ∈ spanGraph g :=
    Submodule.subset_span ⟨_,_,(eq _ _).mpr (real x).symm,rfl⟩
  have h := (sp _ _).mp m
  rw [← e,h]
  exact (funext ((ρ).map_mulVec b x)).symm

lemma graph_columns_at {g : (m → ℚ) → (n → ℚ) → Prop}
    (eq : ∀ v w, g v w ↔ i (η w) = u v)
    (sp : ∀ v w, (v,w) ∈ spanGraph g ↔ j *ᵥ w = v)
    (col : ∀ w, w ∈ γ.mulVecLin.range ↔ f (η w) = 0) :
    ∃ Γ : Matrix m k ℚ, Γ.map ρ = j * γ.map ρ ∧
      Γ.mulVecLin.range.map u.toLinearMap = f.ker.map i := by
  obtain ⟨b,h,real⟩ := rational_graph u η i j eq sp
  refine ⟨b * γ,by rw [Matrix.map_mul,h],?_⟩
  ext v
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨η (γ *ᵥ w),(col _).mp ⟨w,rfl⟩,by
      rw [mulVecLin_apply,← mulVec_mulVec,LinearEquiv.coe_coe,real]⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨w,rfl⟩ := η.surjective x
    obtain ⟨z,rfl⟩ := (col w).mpr hx
    exact ⟨_,⟨z,rfl⟩,by rw [mulVecLin_apply,← mulVec_mulVec,LinearEquiv.coe_coe,real]; rfl⟩

variable [DecidableEq n] {H : Hall} {D X : SchFT H.A} {a : D ⟶ X}
    (l : Marking H n (pair a) 1) (s : H.Mark)

theorem full_columns :
    ∃ (k : ℕ) (δ : Matrix n (Fin k) ℚ), GraphColumns l s δ ∧
      ∀ w, w ∈ δ.mulVecLin.range ↔ forgetB _ ℚ 1 a ((l.b s).equivFun.symm w) = 0 := by
  let F := (forgetB _ ℚ 1 a).comp (l.b s).equivFun.symm.toLinearMap
  obtain ⟨k,δ,_,h⟩ := rational_columns F.ker
  have e (w) : w ∈ δ.mulVecLin.range ↔ forgetB _ ℚ 1 a ((l.b s).equivFun.symm w) = 0 := by
    rw [h];rfl
  exact ⟨k,δ,fun j => (e _).mp ⟨Pi.single j 1,by rw [mulVecLin_apply,mulVec_single_one]⟩,e⟩

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.graph_columns_at
#print axioms JSP1045.Prym.Near.full_columns
