import JSP1045.PrymDivBertini

/-! For a general denominator and then a general numerator, the pencil
has disjoint simple zero and pole divisors. Its critical points on the
complement of the poles are Morse, with pairwise distinct values. -/
noncomputable section
set_option maxHeartbeats 92000
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Limits Scheme Filter Set
open OAI.NumberTheory.Transcendence LineBundle

variable {k : Type} [Field k] {X : SchFT k} {L : X.X.Line}
    {s h : X.X.Raw} (W : BranchSystem L s h X.π)

abbrev away (v : W.ι → k) := X.openSub (X.X.unitOpen (W.sectionAt v))
abbrev inc (v : W.ι → k) : W.away v ⟶ X := X.openImm _

lemma denom_unit (v : W.ι → k) :
    IsUnit ((W.inc v).hom.rawMap (W.sectionAt v)) :=
  Pi.isUnit_iff.mpr fun x => (Hom.isUnit_rawMap ..).mpr (isUnit_of_mem_unitOpen x.property)

abbrev denom (v : W.ι → k) := (W.denom_unit v).unit

def ratio (u v : W.ι → k) := (W.inc v).hom.rawMap (W.sectionAt u) * ((W.denom v)⁻¹).val

lemma ratio_reg (u v : W.ι → k) : (W.away v).X.RegOn univ (W.ratio u v) := by
  have hv : ((W.inc v).hom.lineMap (L^2)).Reg (W.denom v).val :=
    (W.reg v).pull (W.inc v).hom
  have hr : (1 : (W.away v).X.Line).Reg (W.ratio u v) := by
    simpa only [ratio,mul_inv_cancel] using ((W.reg u).pull (W.inc v).hom).mul hv.inv
  exact fun x _ => (hr x).scheme

structure Pencil (u v : W.ι → k) : Prop where
  direction : v ≠ 0
  zero : ∃ I, SimpleSection X (L^2) (W.sectionAt u) I
  pole : ∃ I, SimpleSection X (L^2) (W.sectionAt v) I
  disjoint : ∀ x, ¬ IsUnit (W.sectionAt v x) → IsUnit (W.sectionAt u x)
  morse : (W.away v).SimpleMorse (W.ratio u v)
  time : (W.away v).SimpleMorse (-W.ratio u v)

lemma nonzero [Nonempty X.X] :
    ∀ᶠ v in generalCoefficients W.ι k, v ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X.X›
  obtain ⟨i,_⟩ := W.gen.exists_isUnit x
  filter_upwards [eventually_eval_ne_zero (MvPolynomial.X_ne_zero (R := k) i)] with v hv
  intro e
  rw [MvPolynomial.eval_X,e,Pi.zero_apply] at hv
  exact hv rfl

theorem general_pencil [IsAlgClosed k] [Smooth X.π] [IsProper X.π] [Nonempty X.X]
    (hd : ∀ x, X.π.rdim x = 1) (two : (2 : k) ≠ 0) :
    ∀ᶠ v in generalCoefficients W.ι k, ∀ᶠ u in generalCoefficients W.ι k, W.Pencil u v := by
  filter_upwards [W.nonzero,W.simple] with v hv sv
  obtain ⟨I,hI⟩ := sv
  have hfin := support_finite (X := X) hI.transv hd ()
  have hu : ((W.inc v).hom.lineMap (L^2)).Reg (W.denom v).val := (W.reg v).pull _
  have hn : ((W.inc v).hom.lineMap (L^2)).Reg (-W.denom v).val := hu.neg
  have : Smooth (W.away v).π := by
    rw [← (W.inc v).over]
    infer_instance
  filter_upwards [W.simple,W.avoids hfin,W.ratios (W.inc v) _ hu two,
    W.ratios (W.inc v) _ hn two] with u su dis sm tn
  refine ⟨hv,su,⟨I,hI⟩,fun x hx => dis x (not_not.mp (mt (hI.unit x).mpr hx)),sm,?_⟩
  simpa only [ratio,inv_neg,Units.val_neg,mul_neg] using tn

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.general_pencil
