import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SubspaceSystems
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.FractionRing

/-! Saturated Betti coordinates. A rational kernel has an integral
basis with an integral retraction. The same choice works for every
complex sheet and every 2-adic transport. -/
noncomputable section
namespace JSP1045.Prym.Pure
open Matrix Module Function
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems

variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

lemma kernel_split {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V]
    (f : (n → R) →ₗ[R] V) [Module.Projective R (LinearMap.range f)] :
    ∃ l : (n → R) →ₗ[R] LinearMap.ker f, ∀ x : LinearMap.ker f, l x.val = x := by
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let l := LinearMap.id - g.comp f.rangeRestrict
  have h (x) : l x ∈ LinearMap.ker f := by
    have e := congrArg Subtype.val (DFunLike.congr_fun hg (f.rangeRestrict x))
    change f (g (f.rangeRestrict x)) = f x at e
    change f (x - g (f.rangeRestrict x)) = 0
    rw [map_sub,e,sub_self]
  refine ⟨l.codRestrict _ h,fun x => Subtype.ext ?_⟩
  have z : f.rangeRestrict x.val = 0 := Subtype.ext x.prop
  change x.val - g (f.rangeRestrict x.val) = x.val
  rw [z,map_zero,sub_zero]

lemma split_basis {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V]
    (f : (n → R) →ₗ[R] V) [Module.Projective R (LinearMap.range f)]
    (b : Basis m R (LinearMap.ker f)) :
    ∃ (i : Matrix n m R) (l : Matrix m n R), l * i = 1 ∧
      i.mulVecLin.range = LinearMap.ker f := by
  obtain ⟨r,hr⟩ := kernel_split f
  let i := (LinearMap.ker f).subtype.comp b.equivFun.symm.toLinearMap
  let l := b.equivFun.toLinearMap.comp r
  refine ⟨LinearMap.toMatrix' i,LinearMap.toMatrix' l,?_,?_⟩
  · apply ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,one_mulVec]
    exact (congrArg b.equivFun (hr _)).trans (b.equivFun.apply_symm_apply _)
  · change (Matrix.toLin' (LinearMap.toMatrix' i)).range = _
    rw [Matrix.toLin'_toMatrix']
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      b.equivFun.symm.surjective) |>.trans (Submodule.range_subtype _)

local notation "ζ" => algebraMap ℤ ℚ

def ints (n : Type) : (n → ℤ) →ₗ[ℤ] (n → ℚ) where
  toFun x := ζ ∘ x
  map_add' x y := funext fun _ => map_add _ _ _
  map_smul' r x := funext fun i => by simp [Algebra.smul_def]

lemma ints_mul (A : Matrix n m ℤ) (v : m → ℤ) :
    ints n (A *ᵥ v) = A.map ζ *ᵥ ints m v :=
  funext ((algebraMap ℤ ℚ).map_mulVec A v)

lemma rational_kernel (T : Matrix n n ℚ) :
    ∃ (k : ℕ) (i : Matrix n (Fin k) ℤ) (l : Matrix (Fin k) n ℤ),
      l * i = 1 ∧ (i.map ζ).mulVecLin.range = T.mulVecLin.ker := by
  let f := (T.mulVecLin.restrictScalars ℤ).comp (ints n)
  have : Module.Finite ℤ (LinearMap.range f) := Module.Finite.range f
  have : Module.Free ℤ (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ (LinearMap.ker f)
  obtain ⟨i,l,li,eq⟩ := split_basis f b
  have ident (x) (hx : x ∈ T.mulVecLin.ker) (y : n → ℤ) (hy : ints n y = x) :
      i.map ζ *ᵥ (l.map ζ *ᵥ x) = x := by
    have m : y ∈ LinearMap.ker f := by
      change T.mulVecLin (ints n y) = 0
      rw [hy]
      exact hx
    rw [← eq] at m
    obtain ⟨z,rfl⟩ := m
    rw [← hy,Matrix.mulVecLin_apply,ints_mul, mulVec_mulVec (ints _ z) _ _,
      ← Matrix.map_mul,li]
    simp
  refine ⟨_,i,l,li,le_antisymm ?_ ?_⟩
  · rw [mat_range_le_ker]
    apply ext_of_mulVec_single
    intro j
    have h : i.mulVecLin (Pi.single j 1) ∈ LinearMap.ker f := eq.le
      ⟨_,rfl⟩
    change T *ᵥ ints n (i *ᵥ Pi.single j 1) = 0 at h
    rw [← mulVec_mulVec,zero_mulVec]
    simp at h ⊢; exact h
  · intro x hx
    obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
    choose y hy using hd
    have h : ints n y = ζ d.val • x := funext fun j => (hy j).trans (Algebra.smul_def _ _)
    have ne : ζ d.val ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
      (nonZeroDivisors.ne_zero d.prop)
    exact ((i.map ζ).mulVecLin.range.smul_mem_iff ne).mp
      ⟨_,ident _ (T.mulVecLin.ker.smul_mem _ hx) y h⟩

lemma units_restrict {R K : Type} [CommRing R] [Field K] (σ : R →+* K) (hs : Injective σ)
    {i : Matrix n m R} {l : Matrix m n R} (li : l * i = 1)
    {A : GL n R} {B : GL m K} (e : A.val.map σ * i.map σ = i.map σ * B.val) :
    ∃ g : GL m R, GeneralLinearGroup.map σ g = B := by
  have a : (l * A.val * i).map σ = B.val := by
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.mul_assoc,e,← Matrix.mul_assoc,← Matrix.map_mul,li]
    simp
  have b' : A⁻¹.val.map σ * i.map σ = i.map σ * B⁻¹.val := by
    exact (msq_inv (a := B) (b := GeneralLinearGroup.map σ A)
      (f := i.map σ) (f' := i.map σ) e.symm).symm
  have b : (l * A⁻¹.val * i).map σ = B⁻¹.val := by
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.mul_assoc,b',← Matrix.mul_assoc,← Matrix.map_mul,li]
    simp
  refine ⟨⟨l * A.val * i,l * A⁻¹.val * i,?_,?_⟩,Units.ext a⟩
  · apply Matrix.map_injective hs
    dsimp only
    rw [Matrix.map_mul,a,b,Units.mul_inv]; simp
  · apply Matrix.map_injective hs
    dsimp only
    rw [Matrix.map_mul,b,a,Units.inv_mul]; simp

variable {H : Hall} {X : Panel 2 H n} {Y : Panel 2 H m} (f : Y.Map X)
    {i : Matrix n m ℤ} {l : Matrix m n ℤ} (li : l * i = 1) (e : f.β = i.map ζ)
include li e

lemma betti_sub (h : X.BettiIntegral) : Y.BettiIntegral := by
  intro s t r
  obtain ⟨g,hg⟩ := h s t r
  refine units_restrict ζ (IsFractionRing.injective ..) li (A := g) ?_
  have w := f.toMap.shift_intertwines s t r
  rw [e,← hg] at w
  exact w

lemma integral_sub (h : X.Integral) : Y.Integral := by
  intro s t r
  obtain ⟨g,hg⟩ := h s t r
  let ι := algebraMap ℤ ℤ_[2]
  let σ := algebraMap ℤ_[2] ℚ_[2]
  have hli : l.map ι * i.map ι = 1 := by rw [← Matrix.map_mul,li]; simp
  refine units_restrict σ (IsFractionRing.injective ..) hli (A := g) ?_
  have w := f.ar s t r
  have a : f.β.map (algebraMap ℚ ℚ_[2]) = (i.map ι).map σ := by
    rw [e]
    exact congrArg (fun u : ℤ →+* ℚ_[2] => i.map u) (Subsingleton.elim
      ((algebraMap ℚ ℚ_[2]).comp ζ) (σ.comp ι))
  rw [a,← hg] at w
  exact w

end JSP1045.Prym.Pure
#print axioms JSP1045.Prym.Pure.rational_kernel
#print axioms JSP1045.Prym.Pure.integral_sub
