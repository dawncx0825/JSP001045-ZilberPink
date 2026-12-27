import JSP1045.PrymUnitChart
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import JSP1045.PrymNodeDiff
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-! A pair of relative algebraic chart functions with a nodal equation
yields a normalized bidisc chart on the analytic fiber. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Analytic
open AlgebraicGeometry CategoryTheory Scheme

private lemma hol_split (v : Unit ⊕ Unit → ℂ) :
    HolIsoAt (fun w => (w (.inl ()),w (.inr ()))) v := by
  refine ⟨(regAt_apply _).prodMk (regAt_apply _),fun w => Node.cross w.1 w.2,
    regAt_pi.mpr ?_,.of_forall (fun _ => funext ?_),.rfl⟩
  · rintro (_ | _)
    · exact regAt_fst
    · exact regAt_snd
  · rintro (⟨⟩|⟨⟩) <;> rfl

theorem node_chart {X S : Scheme.{0}} {f : X ⟶ S} {s : S.pt ℂ} {d : X ⟶ X}
    (w : d ≫ f = f) (sq : d ≫ d = 𝟙 X) (x : f.An s) (fixed : d.pt x.1 = x.1)
    {a b c t : X.Raw} (ra : X.RegAt x.1.support a) (rb : X.RegAt x.1.support b)
    (rc : X.RegAt x.1.support c) (na : ¬ IsUnit (a x.1.support)) (nb : ¬ IsUnit (b x.1.support))
    (uc : IsUnit (c x.1.support)) (chart : f.Chart x.1.support (Node.cross (a x.1.support) (b x.1.support)))
    (eqn : a*b = t*c) (da : d.rawMap a = b) (db : d.rawMap b = a) (dc : d.rawMap c = c) :
    ∃ e : OpenPartialHomeomorph (f.An s) (ℂ × ℂ), x ∈ e.source ∧ e x = 0 ∧
      ∀ z ∈ e.source, z.1.eval t = (e z).1 * (e z).2 ∧ d.an w z ∈ e.source ∧
        e (d.an w z) = (e z).swap := by
  have hi : HolIsoAt (fun z : f.An s => (z.1.eval a,z.1.eval b)) x := by
    have ch : f.Chart x.1.support (fun i => Node.cross a b i x.1.support) := by
      convert chart using 1
      funext j
      cases j <;> rfl
    have he := ch.holIsoAt_an (x := x) (Node.cross a b) (by
      rintro (_ | _)
      · exact ra
      · exact rb)
    exact (hol_split _).comp he
  apply unit_chart (A := fun z : f.An s => z.1.eval c) hi
    (Prod.ext ((x.1.eval_eq_zero_iff a).mpr na) ((x.1.eval_eq_zero_iff b).mpr nb))
    (Scheme.Hom.regAt_eval rc) ((x.1.eval_ne_zero_iff c).mpr uc) (d.continuous_an w)
    _ (Subtype.ext fixed)
  · refine .of_forall fun z => ?_
    change z.1.eval a * z.1.eval b = z.1.eval t * z.1.eval c ∧
      ((d.pt z.1).eval a,(d.pt z.1).eval b) = (z.1.eval b,z.1.eval a) ∧
      (d.pt z.1).eval c = z.1.eval c
    simp [← map_mul,eqn,pt.eval_pt,da,db,dc]
  · intro z
    apply Subtype.ext
    change d.pt (d.pt z.1) = z.1
    rw [← pt.pt_comp,sq,pt.pt_id]

end JSP1045.Prym
#print axioms JSP1045.Prym.node_chart
