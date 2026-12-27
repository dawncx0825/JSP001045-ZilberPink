import JSP1045.MarkFrobBasis
import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Weights

/-! Refining the weight-one part by kernels of successive factors of
a Weil annihilator. Allows repeated roots and nontrivial extensions. -/
noncomputable section
namespace JSP1045.FrobWeight

open Matrix Polynomial
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open PeriodRelations.EffectivePlaces

variable {n : Type} [Fintype n] [DecidableEq n] {M : MHS n} {F : GL n ℂ} {q : ℝ}

structure Relative (q : ℝ) (M : MHS n) (F : GL n ℂ) : Prop where
  bot : M.W (-1) = ⊥
  top : M.W 2 = ⊤
  fixed (v) : v ∈ M.W 0 → F.val *ᵥ v = v
  stable (v) : v ∈ M.W 1 → F.val *ᵥ v ∈ M.W 1
  middle : ∃ p : Polynomial ℂ, p.Monic ∧ (∀ z, p.IsRoot z → ‖z‖ ^ 2 = q) ∧
    ∀ v ∈ M.W 1, aeval F.val p *ᵥ v ∈ M.W 0
  high (v) : F.val *ᵥ v - (q : ℂ) • v ∈ M.W 1

def product (l : List ℂ) : Polynomial ℂ := (l.map fun z => X - C z).prod

lemma Relative.roots (h : Relative q M F) :
    ∃ l : List ℂ, (∀ z ∈ l, ‖z‖ ^ 2 = q) ∧
    ∀ v ∈ M.W 1, aeval F.val (product l) *ᵥ v ∈ M.W 0 := by
  obtain ⟨p,m,hp,k⟩ := h.middle
  refine ⟨p.roots.toList,fun z e => hp z (isRoot_of_mem_roots (by simpa using e)),?_⟩
  have e : product p.roots.toList = p := by
    rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic m]
    simp [product]
  rwa [e]

def flag (M : MHS n) (F : GL n ℂ) (l : List ℂ) (i : ℤ) : Submodule ℂ (n → ℂ) :=
  if i < 0 then ⊥ else if (l.length : ℤ) < i then ⊤ else
    M.W 1 ⊓ (M.W 0).comap (aeval F.val (product (l.take i.toNat))).mulVecLin

variable {l : List ℂ}

lemma mem_flag {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ l.length) (x : n → ℂ) :
    x ∈ flag M F l i ↔ x ∈ M.W 1 ∧ aeval F.val (product (l.take i.toNat)) *ᵥ x ∈ M.W 0 := by
  rw [flag,ite_eq_right (not_lt.mpr hi),ite_eq_right (not_lt.mpr hi')]
  rfl

lemma flag_zero : flag M F l 0 = M.W 0 := by
  ext x
  rw [mem_flag le_rfl (by omega)]
  simp only [Int.toNat_zero,List.take_zero,product,List.map_nil,List.prod_nil,map_one,one_mulVec]
  exact ⟨fun h => h.2,fun h => ⟨M.opposed.monoW (by decide : (0 : ℤ) ≤ 1) h,h⟩⟩

lemma flag_full (kill : ∀ v ∈ M.W 1, aeval F.val (product l) *ᵥ v ∈ M.W 0) :
    flag M F l l.length = M.W 1 := by
  ext x
  rw [mem_flag (by omega) le_rfl, Int.toNat_natCast,List.take_length]
  exact ⟨fun h => h.1,fun h => ⟨h,kill x h⟩⟩

private lemma product_step (l : List ℂ) {i : ℤ} (hi : 0 ≤ i) (hi' : i < l.length) :
    ∃ z ∈ l, product (l.take (i+1).toNat) = product (l.take i.toNat) * (X - C z) := by
  have e : i.toNat < l.length := by omega
  refine ⟨l[i.toNat],List.getElem_mem e,?_⟩
  rw [show (i+1).toNat = i.toNat + 1 by omega, List.take_succ_eq_append_getElem e]
  simp only [product,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]

lemma flag_mono (h : Relative q M F) (l : List ℂ) : Monotone (flag M F l) := by
  refine monotone_int_of_le_succ fun i => ?_
  by_cases lo : i < 0
  · rw [flag,ite_eq_left lo]
    exact bot_le
  by_cases hi : (l.length : ℤ) < i+1
  · have htop : flag M F l (i+1) = ⊤ := by rw [flag,ite_eq_right (by omega),ite_eq_left hi]
    rw [htop]
    exact le_top
  obtain ⟨z,_,e⟩ := product_step l (i := i) (by omega) (by omega)
  intro v hv
  obtain ⟨hv,eq⟩ := (mem_flag (by omega) (by omega) v).mp hv
  refine (mem_flag (by omega) (by omega) v).mpr ⟨hv,?_⟩
  rw [e,mul_comm,map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    ← mulVec_mulVec,sub_mulVec,smul_mulVec,one_mulVec,h.fixed _ eq]
  exact (M.W 0).sub_mem eq ((M.W 0).smul_mem z eq)

def wtAt (L : ℕ) (i : ℤ) : ℤ := if i ≤ 0 then 0 else if i ≤ L then 1 else 2

lemma flag_step (h : Relative q M F) (hl : ∀ z ∈ l, ‖z‖ ^ 2 = q)
    (kill : ∀ v ∈ M.W 1, aeval F.val (product l) *ᵥ v ∈ M.W 0)
    (i : ℤ) (hi : 0 ≤ i) (hj : i ≤ (l.length : ℤ) + 1) :
    ∃ z : ℂ, ‖z‖ ^ 2 = q ^ wtAt l.length i ∧
      ∀ v ∈ flag M F l i, F.val *ᵥ v - z • v ∈ flag M F l (i-1) := by
  by_cases a : i = 0
  · subst i
    refine ⟨1,by simp [wtAt],fun v hv => ?_⟩
    rw [flag_zero] at hv
    rw [h.fixed _ hv,one_smul,sub_self]; exact Submodule.zero_mem _
  by_cases b : i ≤ (l.length : ℤ)
  · obtain ⟨z,hz,e⟩ := product_step l (i := i-1) (by omega) (by omega)
    refine ⟨z,by rw [wtAt,ite_eq_right (by omega),ite_eq_left b,zpow_one]; exact hl z hz,fun v hv => ?_⟩
    obtain ⟨hv,k⟩ := (mem_flag hi b v).mp hv
    refine (mem_flag (by omega) (by omega) _).mpr
      ⟨(M.W 1).sub_mem (h.stable _ hv) ((M.W 1).smul_mem _ hv),?_⟩
    rw [sub_add_cancel] at e
    rw [e,map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
      ← mulVec_mulVec,sub_mulVec,smul_mulVec,one_mulVec] at k
    exact k
  · refine ⟨q,?_,fun v _ => ?_⟩
    · rw [wtAt,ite_eq_right (by omega),ite_eq_right b,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      norm_num
    · rw [show i-1 = (l.length : ℤ) by omega,flag_full kill]
      exact h.high _

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.flag_step
