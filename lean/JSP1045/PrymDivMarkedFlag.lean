import JSP1045.PrymDivGraphHodge
import JSP1045.PrymGraphShearRange
import JSP1045.PrymDivGraphReduction
import Mathlib.Data.Matrix.ColumnRowPartitioned
import JSP1045.PrymDivTensorMark
import JSP1045.PrymArcInertia
import JSP1045.PrymModelHodge
import JSP1045.PrymFocusPanel

/-! In two steps it suffices to lift the first Hodge step, provided
the two lower weights can be read off from the image. No ranks of
the limiting filtration enter this argument. -/
noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence Groups
local notation "η" => algebraMap ℚ ℂ
variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] [DecidableEq k]

section
variable {X : MHS m}

private lemma split_flag (lo : X.F 0 = ⊤) (hi : X.F 2 = ⊥) (z : m → ℂ) :
    ∃ u ∈ X.F 1, ∃ v ∈ X.W 1, star v ∈ X.F 1 ∧ z - u - v ∈ X.W 0 := by
  have a := X.opposed.spanning 2 1 2 rfl
  rw [show (2:ℤ)-1=1 by decide,(weights lo hi).2,hi,OrderIso.map_bot,inf_bot_eq,
    sup_bot_eq,top_inf_eq] at a
  obtain ⟨w,hw,f,hf,rfl⟩ := Submodule.mem_sup.mp (a (show z ∈ (⊤ : Submodule ℂ (m → ℂ)) from Submodule.mem_top))
  have b := X.opposed.spanning 1 1 1 rfl
  rw [show (1:ℤ)-1=0 by decide] at b
  obtain ⟨t,ht,v,hv,rfl⟩ := Submodule.mem_sup.mp (b hw)
  obtain ⟨s,hs,g,hg,rfl⟩ := Submodule.mem_sup.mp ht
  refine ⟨f+g,add_mem hf hg.2,v,hv.1,hv.2,?_⟩
  convert hs using 1
  abel

private lemma unique_flag (lo : X.F 0 = ⊤) (hi : X.F 2 = ⊥)
    {u v : m → ℂ} (hu : u ∈ X.F 1) (hv : v ∈ X.W 1)
    (bar : star v ∈ X.F 1) (h : u - v ∈ X.W 0) : u = 0 := by
  have hu₁ : u ∈ X.W 1 := by
    simpa only [sub_add_cancel] using (add_mem (X.opposed.monoW (by decide : (0:ℤ) ≤ 1) h) hv)
  have a := X.opposed.disjoint 1 1 1 rfl
  rw [show (1:ℤ)-1=0 by decide] at a
  have hu₀ : u ∈ X.W 0 := by
    apply a
    exact ⟨Submodule.mem_sup.mpr ⟨0,zero_mem _,u,⟨hu₁,hu⟩,zero_add u⟩,
      Submodule.mem_sup.mpr ⟨u-v,h,v,⟨hv,bar⟩,sub_add_cancel ..⟩⟩
  have d := X.opposed.disjoint 0 1 0 rfl
  rw [show (0:ℤ)-1= -1 by decide,(weights lo hi).1,lo,OrderIso.map_top,
    bot_sup_eq,bot_sup_eq,inf_top_eq] at d
  suffices u ∈ (⊥ : Submodule ℂ (m → ℂ)) by simpa using this
  apply d
  exact ⟨⟨hu₀,hu⟩,hu₀⟩

end

omit [Fintype m] [DecidableEq k] [DecidableEq m] in
lemma conj_rat_mul (i : Matrix m k ℚ) (x : k → ℂ) :
    star (i.map η *ᵥ x) = i.map η *ᵥ star x := by
  ext a
  simp [mulVec,dotProduct,star_sum,star_mul,mul_comm]

theorem flag_test {X : MHS m} {Y : MHS n}
    (x₀ : X.F 0 = ⊤) (x₂ : X.F 2 = ⊥) (y₀ : Y.F 0 = ⊤) (y₂ : Y.F 2 = ⊥)
    (i : Matrix m k ℚ) (j : Matrix n k ℚ)
    (mono : Injective i.mulVec)
    (w₀ : ∀ t, j.map η *ᵥ t ∈ Y.W 0 → i.map η *ᵥ t ∈ X.W 0)
    (w₁ : ∀ t, j.map η *ᵥ t ∈ Y.W 1 → i.map η *ᵥ t ∈ X.W 1)
    (f₁ : ∀ z ∈ Y.F 1, ∃ t, i.map η *ᵥ t ∈ X.F 1 ∧ j.map η *ᵥ t = z)
    (t : k → ℂ) (ht : i.map η *ᵥ t ∈ X.F 1) : j.map η *ᵥ t ∈ Y.F 1 := by
  obtain ⟨u,hu,v,hv,hb,h⟩ := split_flag y₀ y₂ (j.map η *ᵥ t)
  obtain ⟨a,ha,ea⟩ := f₁ u hu
  obtain ⟨b,hb',eb⟩ := f₁ (star v) hb
  have ev : j.map η *ᵥ star b = v := by rw [← conj_rat_mul,eb,star_star]
  have zero := unique_flag x₀ x₂ (sub_mem ht ha)
    (w₁ (star b) (by rw [ev];exact hv))
    (by rw [conj_rat_mul,star_star];exact hb')
    (by rw [← mulVec_sub,← mulVec_sub];apply w₀;rw [mulVec_sub,mulVec_sub,ea,ev];exact h)
  have z := sub_eq_zero.mp zero
  rw [(i.injective_mulVec_map_iff η).mpr mono z,ea];exact hu

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.flag_test
end

/-! Read the test for F¹ on the unclocked system, using opposition
only on the actual clock quotient. -/
noncomputable section
set_option maxHeartbeats 265000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence Groups
local notation "η" => algebraMap ℚ ℂ
variable {m n k l : Type} [Fintype m] [Fintype n] [Fintype k] [Fintype l]
    [DecidableEq m] [DecidableEq n] [DecidableEq k] [DecidableEq l]

theorem flag_source {X : MHS m} {Y : MHS l}
    (x₀ : X.F 0 = ⊤) (x₂ : X.F 2 = ⊥) (y₀ : Y.F 0 = ⊤) (y₂ : Y.F 2 = ⊥)
    (P : Matrix n n ℚ) (i : Matrix n k ℚ) (j : Matrix l k ℚ) (L : Matrix m n ℚ)
    (inj : Injective i.mulVec) (lift : Injective L.mulVec) (sq : P * P = 0)
    (sh : ∀ x, ∃ y, i *ᵥ y = P *ᵥ (i *ᵥ x) ∧ j *ᵥ y = 0)
    (zero : X.W 0 = (P.map η).mulVecLin.range.map (L.map η).mulVecLin)
    (one : X.W 1 = (P.map η).mulVecLin.ker.map (L.map η).mulVecLin)
    (F : Submodule ℂ (n → ℂ))
    (flag : ∃ c : ℂ, ∀ z, z ∈ X.F 1 ↔
      ∃ x ∈ F, L.map η *ᵥ (x - c • (P.map η *ᵥ x)) = z)
    (w₀ : ∀ t, j.map η *ᵥ t ∈ Y.W 0 → i.map η *ᵥ t ∈ (P.map η).mulVecLin.range)
    (w₁ : ∀ t, j.map η *ᵥ t ∈ Y.W 1 → P.map η *ᵥ (i.map η *ᵥ t) = 0)
    (f₁ : ∀ z ∈ Y.F 1, ∃ t, i.map η *ᵥ t ∈ F ∧ j.map η *ᵥ t = z)
    (t : k → ℂ) (ht : i.map η *ᵥ t ∈ F) : j.map η *ᵥ t ∈ Y.F 1 := by
  obtain ⟨c,hc⟩ := flag
  obtain ⟨D,d,z,-⟩ := shear_operator inj sq sh
  let g (a : k → ℂ) := a - c • (D *ᵥ a)
  have e (a) : j.map η *ᵥ g a = j.map η *ᵥ a := by
    unfold g
    rw [mulVec_sub,mulVec_smul,mulVec_mulVec,z,zero_mulVec,smul_zero,sub_zero]
  have h (a) (ha : i.map η *ᵥ a ∈ F) : (L*i).map η *ᵥ g a ∈ X.F 1 := by
    refine (hc _).mpr ⟨_,ha,?_⟩
    unfold g
    rw [Matrix.map_mul,← mulVec_mulVec]
    congr 1
    rw [mulVec_sub,mulVec_smul,mulVec_mulVec,mulVec_mulVec,d]
  rw [← e]
  refine flag_test x₀ x₂ y₀ y₂ (L*i) j (minj_mul lift inj) ?_ ?_ ?_ _ (h t ht)
  · intro a ha
    rw [zero,Matrix.map_mul,← mulVec_mulVec]
    exact ⟨_,w₀ a ha,rfl⟩
  · intro a ha
    rw [one,Matrix.map_mul,← mulVec_mulVec]
    exact ⟨_,show i.map η *ᵥ a ∈ (P.map η).mulVecLin.ker from w₁ a ha,rfl⟩
  intro w hw
  obtain ⟨a,ha,ea⟩ := f₁ w hw
  exact ⟨g a,h a ha,(e a).trans ea⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.flag_source
end

/-! A finite, possibly redundant set of measured classes realizes
the rational graph if the target columns span, and graph classes
omitted by the target occur in the first coordinates. A distinguished
subset of columns carries the first Hodge step. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.Graph
open Matrix Function Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
local notation "η" => algebraMap ℚ ℂ

variable {n l k r : Type} [Fintype n] [Fintype l] [Fintype k] [Fintype r]
    [DecidableEq k] (i : Matrix n k ℚ) (j : Matrix l k ℚ)
    (X : Matrix n r ℂ) (Y : Matrix l r ℂ)

lemma column_matrix (col : ∀ a, ∃ x, i.map η *ᵥ x = X.col a ∧ j.map η *ᵥ x = Y.col a) :
    ∃ A : Matrix k r ℂ, i.map η * A = X ∧ j.map η * A = Y := by
  choose v h g using col
  refine ⟨Matrix.of (fun z a => v a z),?_,?_⟩
  · ext z a;exact congrFun (h a) z
  · ext z a;exact congrFun (g a) z

lemma column_zero (mono : Injective i.mulVec)
    (A : Matrix k r ℂ) (h : i.map η * A = X)
    (zero : ∀ x, j *ᵥ x = 0 → η ∘ (i *ᵥ x) ∈ X.mulVecLin.range) :
    (j.map η).mulVecLin.ker ≤ A.mulVecLin.range := by
  classical
  obtain ⟨d,b,_,e⟩ := Near.rational_columns j.mulVecLin.ker
  have c := (mat_exact_scalar η b j).mpr (mat_exact_iff.mpr e.symm)
  rw [mat_exact_iff.mp c,range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  let v : Fin d → ℚ := Pi.single a 1
  obtain ⟨w,hw⟩ := zero (b *ᵥ v) ((mat_exact_iff.mpr e.symm) _ |>.mpr ⟨v,rfl⟩)
  refine ⟨w,(i.injective_mulVec_map_iff η).mpr mono ?_⟩
  have mi : η ∘ (i *ᵥ (b *ᵥ v)) = i.map η *ᵥ (η ∘ (b *ᵥ v)) :=
    funext ((η).map_mulVec i _)
  have mb : η ∘ (b *ᵥ v) = b.map η *ᵥ (η ∘ v) := funext ((η).map_mulVec b _)
  rw [mulVecLin_apply,mulVec_mulVec,h,← mulVecLin_apply,hw,mi,mb]
  have eq : η ∘ v = Pi.single a 1 := by ext z;simp [v,Pi.single_apply,apply_ite]
  rw [eq,mulVec_single_one]

theorem column_test (mono : Injective i.mulVec)
    (col : ∀ a, ∃ x, i.map η *ᵥ x = X.col a ∧ j.map η *ᵥ x = Y.col a)
    (onto : Surjective Y.mulVec)
    (zero : ∀ x, j *ᵥ x = 0 → η ∘ (i *ᵥ x) ∈ X.mulVecLin.range) :
    (fromRows X Y).mulVecLin.range = ((fromRows i j).map η).mulVecLin.range := by
  obtain ⟨A,h,g⟩ := column_matrix i j X Y col
  have cover := column_zero i j X mono A h zero
  have sur : Surjective A.mulVec := by
    intro x
    obtain ⟨w,hw⟩ := onto (j.map η *ᵥ x)
    have hz : x - A *ᵥ w ∈ (j.map η).mulVecLin.ker := by
      rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,mulVec_mulVec,g,hw,sub_self]
    obtain ⟨u,hu⟩ := cover hz
    exact ⟨u+w,by rw [mulVec_add,← mulVecLin_apply,hu,sub_add_cancel]⟩
  have eq : (fromRows i j).map η * A = fromRows X Y := by rw [fromRows_map,fromRows_mul,h,g]
  rw [← eq,mat_range_mul_of_surjective sur]

theorem column_flags
    (col : ∀ a, ∃ x, i.map η *ᵥ x = X.col a ∧ j.map η *ᵥ x = Y.col a)
    (F : Submodule ℂ (n → ℂ)) (G : Submodule ℂ (l → ℂ))
    (good : Set r) (left : ∀ a ∈ good, X.col a ∈ F)
    (right : G ≤ Submodule.span ℂ (Y.col '' good)) :
    ∀ z ∈ G, ∃ t, i.map η *ᵥ t ∈ F ∧ j.map η *ᵥ t = z := by
  suffices G ≤ (F.comap (i.map η).mulVecLin).map (j.map η).mulVecLin from
    fun _ hz => this hz
  apply right.trans
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨x,hx,hy⟩ := col a
  exact ⟨x,show i.map η *ᵥ x ∈ F from hx.symm ▸ left a ha,hy⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.column_test
#print axioms JSP1045.Prym.Graph.column_flags
end

/-! Before introducing a clock, the logarithmic lattice produces a
marked mixed Hodge structure on the nearby fiber. Its two low weights
contain respectively the image and kernel of positive monodromy minus
the identity. This is enough to apply the opposition test. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.Graph
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Transport
open Lattice.Chart FlagGeneration.CurveDetection Disk
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable {n l k : Type} [Fintype n] [DecidableEq n]
    [Fintype l] [DecidableEq l] [Fintype k] [DecidableEq k]

lemma mark_weights {N T U : Matrix n n ℂ} (nil : IsNilpotent N) (sq : T*T = 0)
    (rel : U * (1+T) = NormedSpace.exp (-N) * U) :
    (∀ x ∈ T.mulVecLin.range, U *ᵥ x ∈ mw N (-1)) ∧
    (∀ x, T *ᵥ x = 0 → U *ᵥ x ∈ mw N 0) := by
  have eq : (NormedSpace.exp (-N) - 1) * U = U * T := by
    rw [Matrix.sub_mul,Matrix.one_mul,← rel,Matrix.mul_add,Matrix.mul_one,add_sub_cancel_left]
  have ker (x) (h : T *ᵥ x = 0) : N *ᵥ U *ᵥ x = 0 := by
    have r := (exp_mulVec_pow_iff nil.neg 1 (U *ᵥ x)).mp (by
      rw [pow_one,mulVec_mulVec,eq,← mulVec_mulVec,h,mulVec_zero])
    simpa only [pow_one,neg_mulVec,neg_eq_zero] using r
  refine ⟨?_,fun x h => ker_mw N 1 (by rw [pow_one];exact ker x h)⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := (exp_image_iff nil.neg (U *ᵥ T *ᵥ x)).mp
    ⟨U *ᵥ x,by rw [mulVec_mulVec,eq,mulVec_mulVec]⟩
  have e : N *ᵥ (-y) = U *ᵥ T *ᵥ x := by rw [mulVec_neg,← neg_mulVec];exact hy
  have hh := ker (T *ᵥ x) (by rw [mulVec_mulVec,sq,zero_mulVec])
  rw [mulVecLin_apply]
  simpa only [pow_one,e] using mem_mw (N := N) (a := -1) (v := -y) (j := 1) (k := 0)
    (by decide) (by simpa only [Nat.zero_add,pow_one,e] using hh)

variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H} {x : J.Pt}
    {z : o.ψ b.t = 0} {V : Coeff (H b) n}
    (R : Model b V) (a : Bank.Arc b o z x)

theorem marked_flag (good : V.Good) (wt : V.w = 1)
    (grade : ∀ i, 0 ≤ V.grade i ∧ V.grade i ≤ 1)
    (nz : o.pt x R.L.a ≠ 0)
    (P : Matrix n n ℚ) (sq : P * P = 0)
    (tr : (V.tr _ _ a.inertia).val = 1 + P.map ρ)
    (i : Matrix n k ℚ) (j : Matrix l k ℚ) (mono : Injective i.mulVec)
    (Y : MHS l) (lo : Y.F 0 = ⊤) (hi : Y.F 2 = ⊥)
    (w₀ : ∀ t, j.map η *ᵥ t ∈ Y.W 0 → i.map η *ᵥ t ∈ (P.map η).mulVecLin.range)
    (w₁ : ∀ t, j.map η *ᵥ t ∈ Y.W 1 → P.map η *ᵥ (i.map η *ᵥ t) = 0) :
    ∃ (N : Matrix n n ℂ) (C : GL n ℂ), IsNilpotent N ∧
      ∃ lim : FaceLimit b (o.pt x) R.localCoeff.P N C,
        let F := (standardFiltration V.grade 1).map (lim.marked a.approach).val.mulVecLin
        (∀ y ∈ Y.F 1, ∃ t, i.map η *ᵥ t ∈ F ∧ j.map η *ᵥ t = y) →
        ∀ t, i.map η *ᵥ t ∈ F → j.map η *ᵥ t ∈ Y.F 1 := by
  have t : o.pt x b.t = 0 := by change x (o.ψ b.t) = 0; rw [z,map_zero]
  obtain ⟨A,C,nil,_,face,_,X,hf,hw⟩ := R.face_hodge good t nz
  have nil' : IsNilpotent (logTurn A) := nil.map (RingHom.mapMatrix η)
  have lim : FaceLimit b (o.pt x) R.localCoeff.P (logTurn A) C := by
    intro p q h
    obtain ⟨U,hU⟩ := face h
    refine ⟨U,hU.congr' ?_⟩
    have ok : ∀ᶠ r in 𝓝[>] (0:I), R.Valid (p r) :=
      ((Sol.continuous_apply R.L.a).continuousAt.tendsto.comp h.lim).eventually_ne nz
    filter_upwards [ok] with r hr
    rw [R.eq_valid hr]
  refine ⟨_,C,nil',lim,?_⟩
  intro F lift v hv
  let U := lim.mark a.approach
  have rel := a.inertia_exp R.localCoeff (R.local_equiv good) lim nil' (1+P) (by
    rw [map_plus,Matrix.map_one _ (map_zero _) (map_one _)];exact tr)
  rw [map_plus,Matrix.map_one _ (map_zero _) (map_one _)] at rel
  have sq' : P.map η * P.map η = 0 := by rw [← Matrix.map_mul,sq,Matrix.map_zero _ (map_zero _)]
  obtain ⟨w,z'⟩ := mark_weights nil' sq' rel
  have h₀ : X.F 0 = ⊤ := by
    rw [hf]
    apply top_unique
    intro y _
    obtain ⟨m,rfl⟩ := msurj_gl C y
    exact ⟨m,fun j hj => False.elim ((grade j).1.not_gt hj),rfl⟩
  have h₂ : X.F 2 = ⊥ := by
    rw [hf]
    apply bot_unique
    rintro _ ⟨m,hm,rfl⟩
    rw [show m = 0 from funext fun j => hm j (lt_of_le_of_lt (grade j).2 (by decide)),map_zero]
    exact zero_mem _
  have h (u) (hu : i.map η *ᵥ u ∈ F) : (U.val*i).map η *ᵥ u ∈ X.F 1 := by
    rw [hf,Matrix.map_mul,← mulVec_mulVec]
    obtain ⟨d,hd,e⟩ := hu
    refine ⟨d,hd,?_⟩
    rw [← e,mulVecLin_apply,mulVecLin_apply,FaceLimit.marked,Units.val_mul,mulVec_mulVec]
    change _ = ((GeneralLinearGroup.map η U).val * _) *ᵥ d
    rw [← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul]
  refine flag_test h₀ h₂ lo hi (U.val*i) j (minj_mul (minj_gl U) mono) ?_ ?_ ?_ v (h v hv)
  · intro u hu
    rw [hw,wt,Matrix.map_mul,← mulVec_mulVec]
    exact w _ (w₀ u hu)
  · intro u hu
    rw [hw,wt,Matrix.map_mul,← mulVec_mulVec]
    exact z' _ (w₁ u hu)
  intro y hy
  obtain ⟨v,hv,e⟩ := lift y hy
  exact ⟨v,h v hv,e⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.marked_flag
end

