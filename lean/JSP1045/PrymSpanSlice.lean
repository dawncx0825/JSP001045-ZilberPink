import JSP1045.PrymSpanCoordinates

/-! Obtaining the domain and quotient matrix for slice transport
from the rational specialization relation, without choosing a dyadic
splitting. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Near
open Matrix Function Module
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L

variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
    {g : (m → ℚ) → (n → ℚ) → Prop}

theorem spanGraph.slice {U : Submodule ℚ (m → ℚ)}
    (b : U →ₗ[ℚ] (n → ℚ)) (epi : Surjective b)
    (eq : ∀ v w, g v w ↔ ∃ x : U, x.val = v ∧ b x = w)
    {N : Matrix m m ℚ} {Γ : Matrix m k ℚ}
    (sub : N.mulVecLin.ker ≤ U)
    (var : N.mulVecLin.range ≤ Γ.mulVecLin.range)
    (ker : ∀ v, g v 0 → v ∈ Γ.mulVecLin.range) :
    ∃ (D : Submodule L (m → L)) (β : Matrix n m L),
      (∀ v w, (v,w) ∈ spanGraph g ↔ v ∈ D ∧ β *ᵥ v = w) ∧
      (∀ w, ∃ v ∈ D, β *ᵥ v = w) ∧
      (N.map ρ).mulVecLin.ker ≤ D ∧
      (N.map ρ).mulVecLin.range ≤ (Γ.map ρ).mulVecLin.range ∧
      (∀ v ∈ D, β *ᵥ v = 0 → v ∈ (Γ.map ρ).mulVecLin.range) := by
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
  obtain ⟨a,ha⟩ := minj_iff_leftInverse.mp ((i.injective_mulVec_map_iff ρ).mpr mono)
  let β := u.map ρ * a
  have comp (x) : β *ᵥ i.map ρ *ᵥ x = u.map ρ *ᵥ x := by
    rw [mulVec_mulVec,show β = u.map ρ * a from rfl,Matrix.mul_assoc,ha,Matrix.mul_one]
  refine ⟨(i.map ρ).mulVecLin.range,β,?_,?_,?_,image_scalar var,?_⟩
  · intro v w
    rw [spanGraph.columns col]
    constructor
    · rintro ⟨x,rfl,rfl⟩
      exact ⟨⟨x,rfl⟩,comp x⟩
    · rintro ⟨⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl,(comp x).symm⟩
  · have h : Surjective u.mulVec := by
      intro w
      obtain ⟨x,hx⟩ := (epi.comp sur) w
      exact ⟨x,(val x).trans hx⟩
    have h' : Surjective (u.map ρ).mulVec := by
      rw [surjective_mulVec_iff_rank,rank_map]
      exact (surjective_mulVec_iff_rank _).mp h
    intro w
    obtain ⟨x,rfl⟩ := h' w
    exact ⟨_,⟨x,rfl⟩,comp x⟩
  · obtain ⟨t,j,_,hj⟩ := rational_columns N.mulVecLin.ker
    rw [mat_exact_iff.mp ((mat_exact_scalar ρ j N).mpr (mat_exact_iff.mpr hj.symm))]
    exact image_scalar (show j.mulVecLin.range ≤ i.mulVecLin.range by rw [hj,e]; exact sub)
  rintro _ ⟨x,rfl⟩ h
  rw [mulVecLin_apply,comp] at h
  exact kernel_scalar (i := i) (fun y hy => ker _ ((col _ _).mpr ⟨y,rfl,hy⟩)) _ h

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.spanGraph.slice
