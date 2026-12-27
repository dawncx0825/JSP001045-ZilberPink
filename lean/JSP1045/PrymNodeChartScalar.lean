import JSP1045.PrymNodeDiskChart
import JSP1045.PrymActualNode

/-! Keep the analytic scalar in the absolute node chart. -/
noncomputable section
namespace JSP1045.Prym.Neck
open OAI.NumberTheory.Transcendence Analytic
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
private lemma hol_split (v : Unit ⊕ Unit → ℂ) :
    HolIsoAt (fun w => (w (.inl ()),w (.inr ()))) v := by
  refine ⟨(regAt_apply _).prodMk (regAt_apply _),fun w => Node.cross w.1 w.2,
    regAt_pi.mpr ?_,.of_forall (fun _ => funext ?_),.rfl⟩
  · rintro (_ | _)
    · exact regAt_fst
    · exact regAt_snd
  · rintro (⟨⟩|⟨⟩) <;> rfl


lemma frame_scalar {X S : Scheme.{0}} {f : X ⟶ S} {s : S.pt ℂ} {d : X ⟶ X}
    (w : d ≫ f = f) (x : f.An s) {t : X.Raw} (n : NodeFrame f d t x.val.support) :
    let e := fun z : f.An s => (z.val.eval n.a,z.val.eval n.b)
    ∃ g : f.An s → ℂ, HolAt g x ∧ g x ≠ 0 ∧ HolIsoAt (fun z => g z • e z) x ∧
      g x • e x = 0 ∧
      (∀ᶠ z in 𝓝 x, z.val.eval t = (g z • e z).1 * (g z • e z).2) ∧
      ∀ z, g (d.an w z) = g z ∧ g (d.an w z) • e (d.an w z) = (g z • e z).swap := by
  intro e
  have hi : HolIsoAt e x := by
    have ch : f.Chart x.1.support (fun i => Node.cross n.a n.b i x.1.support) := by
      convert n.chart using 1
      funext j
      cases j <;> rfl
    have he := ch.holIsoAt_an (x := x) (Node.cross n.a n.b) (by
      rintro (_ | _)
      · exact n.ra
      · exact n.rb)
    exact (hol_split _).comp he
  have zero : e x = 0 := Prod.ext ((x.1.eval_eq_zero_iff n.a).mpr n.na)
    ((x.1.eval_eq_zero_iff n.b).mpr n.nb)
  have h (z : f.An s) : (e z).1 * (e z).2 = z.val.eval t * z.val.eval n.c ∧
      e (d.an w z) = (e z).swap ∧ (d.an w z).val.eval n.c = z.val.eval n.c := by
    change z.1.eval n.a * z.1.eval n.b = z.1.eval t * z.1.eval n.c ∧
      ((d.pt z.1).eval n.a,(d.pt z.1).eval n.b) = (z.1.eval n.b,z.1.eval n.a) ∧
      (d.pt z.1).eval n.c = z.1.eval n.c
    simp [← map_mul,n.eqn,pt.eval_pt,n.da,n.db,n.dc]
  obtain ⟨g,hg,nz,iso,ht,deck⟩ := scaled_coordinates (A := fun z : f.An s => z.1.eval n.c)
    (d := d.an w) (p := fun z => z.val.eval t) hi zero
    (Scheme.Hom.regAt_eval n.rc) ((x.1.eval_ne_zero_iff n.c).mpr n.uc) h
  exact ⟨g,hg,nz,iso,by rw [zero,smul_zero],ht,deck⟩

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.frame_scalar
