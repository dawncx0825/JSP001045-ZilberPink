import JSP1045.PrymNodeParam
import JSP1045.PrymNearVariable

/-! The whole double cover, with no choice of time section, has
simultaneous nodal charts over its free parameters. -/
noncomputable section
namespace JSP1045.Prym.Neck
open AlgebraicGeometry CategoryTheory Scheme Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Filter Topology

private lemma pair_iso (v : Unit ⊕ Unit → ℂ) :
    HolIsoAt (fun w => (w (.inl ()),w (.inr ()))) v := by
  refine ⟨(regAt_apply _).prodMk (regAt_apply _),fun w => Node.cross w.1 w.2,
    regAt_pi.mpr ?_,.of_forall (fun _ => funext ?_),.rfl⟩
  · rintro (_ | _)
    · exact regAt_fst
    · exact regAt_snd
  · rintro (⟨⟩|⟨⟩) <;> rfl

lemma param_frame {X S : Scheme.{0}} {d : X ⟶ X} {f : X ⟶ S}
    {t : X.Raw} {x : X.pt ℂ} (n : NodeFrame f d t x.support)

    {ι : Type} [Fintype ι] (b : S.pt ℂ → ι → ℂ) (hb : HolIsoAt b (f.pt x)) :
    let e := fun z : X.pt ℂ => (z.eval n.a,z.eval n.b)
    ∃ g : X.pt ℂ → ℂ, HolAt g x ∧ g x ≠ 0 ∧
      HolIsoAt (fun z => (f.pt z,g z • e z)) x ∧ g x • e x = 0 ∧
      (∀ᶠ z in 𝓝 x, z.eval t = (g z • e z).1 * (g z • e z).2) ∧
      ∀ z, g (d.pt z) = g z ∧ g (d.pt z) • e (d.pt z) = (g z • e z).swap := by
  let e := fun z : X.pt ℂ => (z.eval n.a,z.eval n.b)
  have ch : f.Chart x.support (fun i => Node.cross n.a n.b i x.support) := by
    convert n.chart using 1
    funext j
    cases j <;> rfl
  have iso := ch.holIsoAt_pt (x := x) (Node.cross n.a n.b) (by
    rintro (_ | _)
    · exact n.ra
    · exact n.rb)
  have he : HolIsoAt (fun z => (f.pt z,e z)) x :=
    ((HolIsoAt.id (x := f.pt x)).prodMap (pair_iso _)).comp
      (f := fun z : X.pt ℂ => (f.pt z,fun i => z.eval (Node.cross n.a n.b i))) (x := x) iso
  have h0 : e x = 0 :=
    Prod.ext ((x.eval_eq_zero_iff n.a).mpr n.na) ((x.eval_eq_zero_iff n.b).mpr n.nb)
  have rel (z : X.pt ℂ) : (e z).1 * (e z).2 = z.eval t * z.eval n.c ∧
      e (d.pt z) = (e z).swap ∧ (d.pt z).eval n.c = z.eval n.c := by
    simp [e,← map_mul,n.eqn,pt.eval_pt,n.da,n.db,n.dc]
  obtain ⟨g,hg,gn,giso,gv,gs⟩ := scaled_family (a := f.pt) (e := e)
    (A := fun z => z.eval n.c) (p := fun z => z.eval t) (d := d.pt)
    b hb he h0 (pt.regAt_eval n.rc) ((x.eval_ne_zero_iff n.c).mpr n.uc) rel
  exact ⟨g,hg,gn,giso,by change g x • e x = 0; rw [h0,smul_zero],gv,gs⟩

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.param_frame
