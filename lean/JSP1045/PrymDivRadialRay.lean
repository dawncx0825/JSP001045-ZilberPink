import JSP1045.PrymDivBasic
import JSP1045.PrymDiskChart

/-! Positive radial arcs with a prescribed section on the time axis.
The marking at the closed point itself is irrelevant. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym.Bank
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Filter _root_.Topology Lattice.Chart
open scoped unitInterval

private theorem lift_half (U : Hall) (g : I → U.Pt) (cg : ContinuousOn g (Set.Ioi 0)) :
    ∃ u : I → U.Mark, ContinuousOn u (Set.Ioi 0) ∧ ∀ i : I, 0 < i → U.loc (u i) = g i := by
  classical
  let A := Set.Ioi (0 : ℝ)
  have := (convex_Ioi (𝕜 := ℝ) (0:ℝ)).contractibleSpace ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩
  have := isOpen_Ioi (a := (0:ℝ)) |>.locallyPathConnectedSpace
  let k (a : A) : I := ⟨min a.val 1, le_min (show 0 < a.val from a.prop).le zero_le_one,min_le_right _ _⟩
  have ck : Continuous k :=
    by unfold k;fun_prop
  let f : C(A,U.Pt) := ⟨_,cg.comp_continuous ck (fun a => show 0 < min a.val 1 from lt_min (show 0 < a.val from a.prop) zero_lt_one)⟩
  let s : A := ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩
  obtain ⟨x,hx⟩ := U.surjective (f s)
  obtain ⟨u,⟨-,eq⟩,_⟩ := U.covering.existsUnique_continuousMap_lifts f s x hx
  let v (i : I) := if h : 0 < i then u ⟨i.val,h⟩ else U.zero
  refine ⟨v,?_,fun i hi => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let l (i : Set.Ioi (0:I)) : A := ⟨i.val.val,i.prop⟩
    have cl : Continuous l :=
      by unfold l;fun_prop
    refine (u.continuous.comp cl).congr fun i => ?_
    change u (l i) = v i.val
    unfold v; rw [dite_eq_left (show 0 < i.val from i.prop)]
  change U.loc (if h : 0 < i then u ⟨i.val,h⟩ else U.zero) = _
  rw [dite_eq_left hi,← Function.comp_apply (f := U.loc),eq]
  change g (k ⟨i.val,hi⟩) = _
  exact congrArg g (Subtype.ext (min_eq_left i.prop.2))

def radial (r : ℝ) : ℂ := Real.log r / (2 * Real.pi * Complex.I : ℂ)

lemma radial_eq {r : ℝ} (pos : 0 < r) : Puiseux.q (radial r) = r := by
  have n : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 from by positivity)) Complex.I_ne_zero
  rw [Puiseux.q,radial,mul_div_cancel₀ _ n,← Complex.ofReal_exp,Real.exp_log pos]

variable {S D : Hall} {b : CurveInduction S}

theorem radial_ray (o : Hom D b.Y.H) (z : o.ψ b.t = 0) (x : D.Pt)
    {ε : ℝ} (pos : 0 < ε) (j : I → b.Y.Pt) (cj : Continuous j)
    (base : j 0 = o.pt x) (time : ∀ i : I, j i b.t = ((i:ℝ)*ε : ℝ)) :
    ∃ a : MarkedRay (H b) (basicEdge b o z) x.toRingHom,
      (∀ i : I, a.ray.point i = (j i).toRingHom) ∧ (∀ i : I, a.ray.z i = radial ((i:ℝ)*ε)) := by
  let g := Function.invFun b.star.loc.pt ∘ j
  have eq (i : I) (hi : 0 < i) : b.star.loc.pt (g i) = j i := by
    apply Function.invFun_eq
    change j i ∈ Set.range b.star.loc.pt
    rw [b.star.range_pt]
    change j i b.t ≠ 0
    rw [time]
    exact Complex.ofReal_ne_zero.mpr (mul_pos (show 0 < i.val from hi) pos).ne'
  have cg : ContinuousOn g (Set.Ioi 0) := by
    intro i hi
    apply ContinuousAt.continuousWithinAt
    apply b.star.openImm.isOpenEmbedding.isEmbedding.continuousAt_iff.mpr
    exact cj.continuousAt.congr ((isOpen_Ioi.eventually_mem hi).mono fun u hu => (eq u hu).symm)
  obtain ⟨u,cu,hu⟩ := lift_half (H b) g cg
  let a : Ray (basicEdge b o z).A :=
    ⟨fun i => (j i).toRingHom,fun i => radial ((i:ℝ)*ε)⟩
  have l (i : I) (hi : 0 < i) : a.point i = ((H b).eval (u i)).comp (basicEdge b o z).loc :=
    congrArg (forget b.Y.H) ((congrArg b.star.loc.pt (hu i hi)).trans (eq i hi)).symm
  have n (i : I) (hi : a.point i (basicEdge b o z).t ≠ 0) : 0 < (i:ℝ)*ε := by
    apply mul_pos _ pos
    rcases i.prop.1.eq_or_lt with v|v
    · exact False.elim (hi (by change j i b.t = 0;rw [time,← v,zero_mul,Complex.ofReal_zero]))
    exact v
  refine ⟨⟨a,u,cu,l,?_,l _ zero_lt_one,(forget b.Y.H).continuous.comp cj,?_,?_⟩,
    fun _ => rfl,fun _ => rfl⟩
  · change (j 0).toRingHom = _
    rw [base]
    rfl
  · intro i hi
    have c := (Real.continuousAt_log (n i hi).ne').comp (f := fun t : I => (t:ℝ)*ε)
      (continuous_subtype_val.mul (continuous_const (y := ε))).continuousAt
    exact (Complex.continuous_ofReal.continuousAt.comp c).div_const
      (2 * Real.pi * Complex.I : ℂ) |>.continuousWithinAt
  exact fun i hi => (radial_eq (n i hi)).trans (time i).symm

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.radial_ray
