import JSP1045.PrymDivCrit

/-! Smooth branch parameters, and their relation to critical times. -/
noncomputable section
set_option maxHeartbeats 85000
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Scheme Set Filter
open OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {X : SchFT k} {L : X.X.Line}
    {s h : X.X.Raw} (W : BranchSystem L s h X.π)

def good : Set (W.ι → k) :=
  {u | ∀ x : X.X, ¬ IsUnit (W.sectionAt u x) →
      X.π.Coord x (fun _ : Unit => W.sectionAt u x)}

lemma simple_good (hd : ∀ x, X.π.rdim x = 1) {u : W.ι → k}
    (hs : ∃ I, SimpleSection X (L^2) (W.sectionAt u) I) : u ∈ W.good := by
  obtain ⟨I,hi⟩ := hs
  exact fun x hn => (hi.chart hd (not_not.mp (mt (hi.unit x).mpr hn))).coord

lemma general_good [Smooth X.π] (hd : ∀ x, X.π.rdim x = 1) :
    ∀ᶠ u in generalCoefficients W.ι k, u ∈ W.good :=
  W.simple.mono fun _ => W.simple_good hd

lemma sectionAt_line (u v : W.ι → k) (z : k) :
    W.sectionAt (u + z • v) = W.sectionAt u + X.π.spCoord z * W.sectionAt v := by
  simp only [sectionAt,Hom.linCombo,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    map_add,map_mul,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

lemma ratio_line (u v : W.ι → k) (z : k) :
    (W.inc v).hom.rawMap (W.sectionAt (u + z • v)) =
      (W.ratio u v + (W.away v).π.spCoord z) * (W.denom v).val := by
  rw [W.sectionAt_line,map_add,map_mul,← Hom.comp_spCoord,(W.inc v).over,
    add_mul,ratio,mul_assoc,Units.inv_mul,mul_one]
  rfl

lemma bad_time [IsAlgClosed k] {u v : W.ι → k} {x : (W.away v).ratPt}
    (hx : x ∈ W.critical u v) : u + W.time u v x • v ∉ W.good := by
  let a := W.sectionAt (u + W.time u v x • v)
  have hz : x.val.eval (W.ratio u v + (W.away v).π.spCoord (W.time u v x)) = 0 := by
    rw [map_add,Hom.eval_spCoord,x.property,Sp.toRingHom_pt,RingHom.id_apply,time,
      map_neg,add_neg_cancel]
  have hv : ¬ IsUnit (a ((W.inc v).hom x.val.support)) := by
    rw [← Hom.isUnit_rawMap (W.inc v).hom]
    apply (pt.eval_eq_zero_iff x.val ((W.inc v).hom.rawMap a)).mp
    dsimp only [a]
    rw [W.ratio_line,map_mul,hz,zero_mul]
  intro hg
  have hc := (hg _ hv).precomp ((W.inc v).hom.smoothAt _)
  rw [(W.inc v).over] at hc
  apply hc.not_critical (fun _ : Unit => (W.inc v).hom.rawMap a) ()
  have hr : (W.away v).π.Critical x.val (W.ratio u v) := Hom.critical_neg.mp hx
  intro d
  dsimp only [a]
  rw [W.ratio_line,Hom.Tangent.raw_mul,hz,Hom.Tangent.raw_add,hr d,
    Hom.spCoord_def,Hom.Tangent.raw_base,zero_add,mul_zero,zero_mul,zero_add]

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.bad_time
