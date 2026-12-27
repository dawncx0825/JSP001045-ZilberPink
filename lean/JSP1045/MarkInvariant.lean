import JSP1045.MarkHodge
import JSP1045.ExpBound
import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
import OAI.NumberTheory.Transcendence.Groups.Lie.Nil
import OAI.NumberTheory.Transcendence.Shared.Rank

/-! Rational changes of Betti frame and the independence of the choice of logarithm. -/

noncomputable section
namespace JSP1045

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink.Period
open AlgebraicGeometry Set Matrix Module

variable {n : Type} [Fintype n] [DecidableEq n]

section Change

variable {M M' : MHS n} {g : GL n ℂ}

theorem mt_conjugate (h : M.IsHom M' g.val) (a : GL n ℂ) (ha : a ∈ M.mt) :
    g * a * g⁻¹ ∈ M'.mt := by
  let f := (MulAut.conj g).toMonoidHom
  have hf : Regular f := regular_const.mulAut_conj regular_id'
  have hq : EquivariantOver ℚ f := by
    intro σ hs x
    have tg : twist σ g = g := Units.ext (h.rat σ hs)
    change twist σ (g * x * g⁻¹) = g * twist σ x * g⁻¹
    rw [twist_mul,twist_mul,twist_inv,tg]
  have incl : M.mt ≤ M'.mt.comap f := by
    apply M.mt_minimal (G := M'.mt.comap f) (M'.zClosed_mt.preimage (f := f) hf) (M'.definedOver_mt.preimage (f := f) hq)
    intro t
    change g * M.action t * g⁻¹ ∈ M'.mt
    have eq : g * M.action t = M'.action t * g := Units.ext (h.comm t)
    rw [eq,mul_inv_cancel_right]
    exact M'.action_mem_mt t
  exact incl ha

theorem mt_tangent_conjugate (h : M.IsHom M' g.val) {A : Matrix n n ℂ}
    (ha : A ∈ tangent M.mt) :
    g.val * A * g⁻¹.val ∈ tangent M'.mt := by
  obtain ⟨D,rfl⟩ := ha
  have e := deriv_mem_lieOf (G := M'.mt)
    (f := fun a : M.mt => g * a.val * g⁻¹)
    ((regular_const.mul regular_subtype_val).mul regular_const)
    (fun a => mt_conjugate h a.val a.property) (by simp) D
  change D.deriv (fun a => g.val * matIncl M.mt a * g⁻¹.val) ∈ tangent M'.mt at e
  rw [D.deriv_mul_const (vRegular_const.mul (vRegular_matIncl M.mt)),
    D.deriv_const_mul (vRegular_matIncl M.mt)] at e
  exact e

private theorem conjugate_dims_le (h : M.IsHom M' g.val) (h' : M'.IsHom M g⁻¹.val) :
    finrank ℂ (tangent M.mt) ≤ finrank ℂ (tangent M'.mt) ∧
    finrank ℂ ↥(tangent M.mt ⊓ parabolic M.F) ≤
      finrank ℂ ↥(tangent M'.mt ⊓ parabolic M'.F) := by
  let f := (conjMatrix g).toLinearEquiv
  have a : (tangent M.mt).map f.toLinearMap ≤ tangent M'.mt := by
    rintro _ ⟨A,hA,rfl⟩
    exact mt_tangent_conjugate h hA
  have b : ((tangent M.mt ⊓ parabolic M.F) : Submodule ℂ (Matrix n n ℂ)).map
      f.toLinearMap ≤ tangent M'.mt ⊓ parabolic M'.F := by
    rintro _ ⟨A,⟨hA,hP⟩,rfl⟩
    refine ⟨mt_tangent_conjugate h hA,?_⟩
    intro i v hv
    have hv' : g⁻¹.val *ᵥ v ∈ M.F i := h'.map_F i ⟨v,hv,rfl⟩
    change (g.val * A * g⁻¹.val) *ᵥ v ∈ M'.F i
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact h.map_F i ⟨_,hP i _ hv',rfl⟩
  exact ⟨(f.finrank_map_eq _).symm.le.trans (Submodule.finrank_mono a),
    (f.finrank_map_eq _).symm.le.trans (Submodule.finrank_mono b)⟩

/-- A rational Hodge isomorphism on a fixed index set preserves flag orbit rank. -/
theorem mtRank_change (h : M.IsHom M' g.val) : mtRank M = mtRank M' := by
  have hg : IsRationalPoint ℚ g := isRationalPoint_gl_iff.mpr h.rat
  have h' : M'.IsHom M g⁻¹.val := by
    apply MHS.isHom_iff.mpr
    refine ⟨hg.inv.gl_val, fun t => ?_⟩
    have eq : g * M.action t = M'.action t * g := Units.ext (h.comm t)
    have eq' : g⁻¹ * M'.action t = M.action t * g⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc,eq,mul_inv_cancel_right]
    exact congrArg Units.val eq'
  have ab := conjugate_dims_le h h'
  have ba := conjugate_dims_le h' (by rw [inv_inv]; exact h)
  have d := (parabolic M.F).mkQ.finrank_map_add_finrank_inf_ker (tangent M.mt)
  have d' := (parabolic M'.F).mkQ.finrank_map_add_finrank_inf_ker (tangent M'.mt)
  rw [Submodule.ker_mkQ] at d d'
  unfold mtRank orbitRank
  omega

end Change

namespace HomologyPeriods

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Add the old homology vector q times the coefficient of the mark. -/
def markMatrix (q : n → ℂ) : Matrix (Option n) (Option n) ℂ :=
  1 + Matrix.of (fun i j => if j = none then incl q i else 0)

theorem markMatrix_apply (q : n → ℂ) (x : Option n → ℂ) :
    markMatrix q *ᵥ x = x + pr x • incl q := by
  rw [markMatrix,add_mulVec,one_mulVec]
  congr 1
  funext i
  change (∑ j : Option n, (if j = none then incl q i else 0) * x j) = x none * incl q i
  simp [mul_comm]

theorem markMatrix_pr (q : n → ℂ) (x : Option n → ℂ) :
    pr (markMatrix q *ᵥ x) = pr x := by
  rw [markMatrix_apply,map_add,map_smul,show pr (incl q) = 0 from rfl,smul_zero,add_zero]

private theorem markMatrix_inv (q : n → ℂ) : markMatrix q * markMatrix (-q) = 1 := by
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec,markMatrix_apply,markMatrix_pr,markMatrix_apply,one_mulVec,
    map_neg,smul_neg,neg_add_cancel_right]

def markShear (q : n → ℂ) : GL (Option n) ℂ :=
  ⟨markMatrix q,markMatrix (-q),markMatrix_inv q,by simpa using markMatrix_inv (-q)⟩

theorem markMatrix_rational {q : n → ℂ} (hq : IsRationalPoint ℚ q) :
    IsRationalPoint ℚ (markMatrix q) := by
  intro σ hs
  rw [markMatrix,twist_add,twist_one]
  congr 1
  ext i j
  have hc : twist σ (incl q) = incl q := by rw [twist_incl,hq σ hs]
  rw [twist_matrix_apply, of_apply]
  split
  · exact congrFun hc i
  · exact map_zero σ

variable (P : HomologyPeriods n V)

theorem markShear_hom {u v : V} {q : n → ℂ}
    (hq : IsRationalPoint ℚ q) (eq : P.period q = v - u) :
    (P.markedMHS u).IsHom (P.markedMHS v) (markShear q).val := by
  refine ⟨markMatrix_rational hq,?_,?_⟩
  · rintro i _ ⟨x,hx,rfl⟩
    change markMatrix q *ᵥ x ∈ P.W i
    change x ∈ P.W i at hx
    by_cases k : i < 0
    · have hz := LinearMap.mem_ker.mp ((P.W_neg_one.le) (P.W_mono (show i ≤ -1 by omega) hx))
      rwa [markMatrix_apply,hz,zero_smul,add_zero]
    · simp [W,k]
  · rintro i _ ⟨x,hx,rfl⟩
    change markMatrix q *ᵥ x ∈ P.F v i
    change x ∈ P.F u i at hx
    unfold F twoStepF at hx ⊢
    split_ifs at hx ⊢
    · trivial
    · rw [LinearMap.mem_ker,markedTheta_apply] at hx ⊢
      rw [markMatrix_pr,markMatrix_apply,map_add,map_smul,
        show P.projPeriod (incl q) = P.period q from rfl, eq,smul_sub]
      rw [sub_eq_zero.mp hx]
      abel
    · have hx' : x = 0 := by simpa using hx
      simp [hx']

/-- Changing the logarithm by a rational period does not change the rank. -/
theorem rank_period {u v : V} {q : n → ℂ}
    (hq : IsRationalPoint ℚ q) (eq : P.period q = v - u) :
    mtRank (P.markedMHS u) = mtRank (P.markedMHS v) :=
  mtRank_change (P.markShear_hom hq eq)

section Exponential

attribute [local instance] expTheory

variable {G : AGp (Sp ℂ)} (P : HomologyPeriods n (LieG G)) (d : G.SemiData)

/-- Only containment of periods is needed for the logarithm to be immaterial. -/
def RationalPeriods : Prop :=
  ∀ a ∈ (expG d).ker, ∃ q : n → ℂ, IsRationalPoint ℚ q ∧ P.period q = a

private theorem exp_onto : Function.Surjective (expG d) :=
  (good d).exp_surjective (Sp.pt (.id ℂ))

def pointRank (x : Points d) : ℕ :=
  mtRank (P.markedMHS ((exp_onto d x).choose))

theorem rank_exp (hp : P.RationalPeriods d) (u : LieG G) :
    mtRank (P.markedMHS u) = P.pointRank d (expG d u) := by
  let v := (exp_onto d (expG d u)).choose
  have hv : expG d v = expG d u := (exp_onto d _).choose_spec
  obtain ⟨q,hq,eq⟩ := hp (v - u) (by
    change expG d (v - u) = 0
    rw [map_sub, hv, sub_self])
  exact P.rank_period hq eq

theorem rank_bounded (U : Set (Points d)) : BddAbove (P.pointRank d '' U) := by
  refine ⟨finrank ℂ (Matrix (Option n) (Option n) ℂ), ?_⟩
  rintro _ ⟨x,_,rfl⟩
  unfold pointRank mtRank orbitRank
  exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_le _)

end Exponential
end HomologyPeriods
end JSP1045

#print axioms JSP1045.mtRank_change
#print axioms JSP1045.HomologyPeriods.rank_period
#print axioms JSP1045.HomologyPeriods.rank_exp
#print axioms JSP1045.HomologyPeriods.rank_bounded
