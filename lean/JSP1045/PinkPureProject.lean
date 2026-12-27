import JSP1045.PinkPureCompact
import OAI.NumberTheory.Transcendence.Geo.An.CP

/-! Projective evaluation of a finite list of sections on the domain.
The definition is total, using the same fallback value at each base point.
Regularity is asserted only off the base locus. -/

noncomputable section
namespace JSP1045.PinkBridge.FormList
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open _root_.AlgebraicGeometry.PSpace (InChart normVec)

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}
    {I J : Type} [Nonempty J] (f : J → L.formSpace Γ)

def affine (j : J) (x : s.D) (i : J) := ratio ((f i).val x) ((f j).val x)

open Classical in
def project (x : s.D) : CP J :=
  if h : ∃ j, (f j).val x ≠ 0 then CP.proj (affine f h.choose x) else CP.proj 0

omit [Nonempty J] in
lemma affine_self {x : s.D} {j : J} (h : (f j).val x ≠ 0) :
    affine f j x j = 1 := ratio_eq h (one_smul ℂ _)

omit [Nonempty J] in
lemma affine_ne {x : s.D} {j : J} (h : (f j).val x ≠ 0) :
    affine f j x ≠ 0 := fun e => one_ne_zero ((affine_self f h).symm.trans (congrFun e j))

lemma norm_project {x : s.D} {j : J} (h : (f j).val x ≠ 0) :
    InChart (project f x) j ∧ normVec j (project f x) = affine f j x := by
  have k : ∃ j, (f j).val x ≠ 0 := ⟨j,h⟩
  rw [project,dite_eq_left k]
  have e (i) : affine f k.choose x i • (f k.choose).val x = (f i).val x :=
    ratio_smul (L.form (f i)) (L.form (f k.choose)) k.choose_spec
  have n : affine f k.choose x j ≠ 0 := by
    intro z
    exact h ((e j).symm.trans (by rw [z,zero_smul]))
  have r := CP.rep_proj (affine_ne f k.choose_spec)
  have p := r.inChart_iff.mpr (isUnit_iff_ne_zero.mpr n)
  refine ⟨p,funext fun i => (ratio_eq h ?_).symm⟩
  rw [← e j,smul_smul,mul_comm,r.mul_normVec p i,e i]

lemma project_eq {x : s.D} {j : J} (h : (f j).val x ≠ 0) :
    project f x = CP.proj (affine f j x) := by
  obtain ⟨i,e⟩ := norm_project f h
  exact (CP.proj_of_rep (e ▸ i.rep)).symm

theorem project_invariant (g : s.G) (hg : g ∈ Γ) (x : s.D) :
    project f (g • x) = project f x := by
  by_cases n : ∃ i, (f i).val x ≠ 0
  · obtain ⟨i,hi⟩ := n
    have ne : (f i).val (g • x) ≠ 0 := by
      rw [(L.form (f i)).eqvt _ hg]
      exact fun e => hi (Matrix.mulVec_injective_of_isUnit (L.unit (s.runit g))
        (e.trans (Matrix.mulVec_zero _).symm))
    rw [project_eq f ne, project_eq f hi]
    exact congrArg CP.proj (funext fun j =>
      ratio_invariant (L.form (f j)) (L.form (f i)) g hg x)
  have n' : ¬∃ i, (f i).val (g • x) ≠ 0 := by
    rintro ⟨i,h⟩
    apply n
    refine ⟨i,fun z => h ?_⟩
    rw [(L.form (f i)).eqvt _ hg,z,Matrix.mulVec_zero]
  simp only [project,dite_eq_right n,dite_eq_right n']

variable [Finite J]

theorem hol_project {x : s.D} {j : J} (h : (f j).val x ≠ 0) :
    HolAt (project f) x := by
  have a : HolAt (affine f j) x := regAt_pi.mpr fun i =>
    ratio_hol (L.form (f i)) (L.form (f j)) h
  apply ((CP.regAt_proj (affine_ne f h)).comp a).congr
  filter_upwards [((L.form (f j)).hol x).continuousAt.eventually_ne h] with y hy
  exact (project_eq f hy).symm

structure Contains (u : Family L Γ I) : Prop where
  member (i : I) : ∃ j, f j = u.f i
  denom : ∃ j, f j = u.g

namespace Contains
variable {f} {u : Family L Γ I} (t : Contains f u)
include t

omit [Finite J] in
theorem reflects {x y : s.D} (h : u.Distinguishes (x,y))
    (e : project f x = project f y) : ∃ g ∈ Γ, g • x = y := by
  obtain ⟨j,hj⟩ := t.denom
  have a := (norm_project f (j := j) (x := x) (hj.symm ▸ h.1)).2
  have b := (norm_project f (j := j) (x := y) (hj.symm ▸ h.2.1)).2
  apply h.2.2
  funext i
  obtain ⟨k,hk⟩ := t.member i
  have c := congrFun (a.symm.trans ((congrArg (normVec j) e).trans b)) k
  unfold affine at c
  rw [hj,hk] at c
  exact c

theorem immersion [Finite I] {x : s.D} (h : u.Jet x) :
    HolImmersionAt (project f) x := by
  obtain ⟨j,hj⟩ := t.denom
  choose k hk using t.member
  have n : (f j).val x ≠ 0 := hj.symm ▸ h.1
  let r := fun p : CP J => fun i => normVec j p (k i)
  have hr : HolAt r (project f x) := regAt_pi.mpr fun i =>
    (CP.regAt_normVec (norm_project f n).1).apply (k i)
  refine HolImmersionAt.of_comp (f := project f) hr (hol_project f n) (h.2.congr ?_)
  filter_upwards [((L.form (f j)).hol x).continuousAt.eventually_ne n] with y hy
  funext i
  change _ = normVec j (project f y) (k i)
  rw [(norm_project f hy).2,affine,hj,hk]
  rfl
end Contains
end JSP1045.PinkBridge.FormList
#print axioms JSP1045.PinkBridge.FormList.project_invariant
#print axioms JSP1045.PinkBridge.FormList.Contains.immersion
#print axioms JSP1045.PinkBridge.FormList.Contains.reflects
