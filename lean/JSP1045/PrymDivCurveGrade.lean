import JSP1045.PrymDivRealize
import JSP1045.MarkSound

/-! Both Hodge grades on the actual Prym coefficient are effective and
at most one. This comes from its geometric panel realization. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Matrix Module SFT
open OAI.NumberTheory.Transcendence Cell Groups PeriodBounds.GeometricFamilies
  PeriodBounds.MarkedSystems BettiFrame MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open IteratedPeriods
local notation "η" => algebraMap ℚ ℂ
variable {H K : Hall} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem sub_curve_bounds {V : Panel 2 H n} {W : Panel 2 H m}
    (f : W.Map V) (inj : f.Mono) (x : H.Mark)
    (lo : (V.fiber x).F 0 = ⊤) (hi : (V.fiber x).F 2 = ⊥) :
    (W.fiber x).F 0 = ⊤ ∧ (W.fiber x).F 2 = ⊥ := by
  let b := f.β.map η
  have mono : Function.Injective b.mulVec := (f.β.injective_mulVec_map_iff _).mpr inj
  have e (r) := (MHS.sys_isHom.mpr (f.morph x)).comap_F_of_mono
    (W.fiber x).sys_hasMHS.isMHS.exhausts mono r
  have c (r) := e r
  simp only [(W.fiber x).sys_hasMHS.F_eq,(V.fiber x).sys_hasMHS.F_eq] at c
  rw [← c 0,← c 2,lo,hi,Submodule.comap_top,Submodule.comap_bot]
  exact ⟨rfl,LinearMap.ker_eq_bot.mpr (show Function.Injective b.mulVecLin from mono)⟩

theorem Displayed.bounds [Geo.Mixed] {k : ℕ} {Q : Panel 2 H (Fin k)}
    {Y : SchFT H.A} {j : Y ⟶ Y} (h : Displayed H Y j Q) (x : H.Mark) :
    (Q.fiber x).F 0 = ⊤ ∧ (Q.fiber x).F 2 = ⊥ := by
  obtain ⟨r,m,b,R,t,f,_,fr,_,_,_,_,_,_,_,inj,_⟩ := h
  have e := Family.first_bounds (V := R) fr.toDefinesRail (fun _ => le_rfl) x
  exact sub_curve_bounds f inj x ((e 0).1 le_rfl) ((e 2).2 (by decide))

theorem coeff_grades {V : Coeff H n} (x : H.Mark)
    (lo : V.flag x 0 = ⊤) (hi : V.flag x 2 = ⊥) (i : n) :
    0 ≤ V.grade i ∧ V.grade i ≤ 1 := by
  let e := (Pi.single i 1 : n → ℂ)
  have unit : e i = 1 := Pi.single_eq_same _ _
  constructor
  · have h : (V.P x).val *ᵥ e ∈ V.flag x 0 := by rw [lo];trivial
    rw [Coeff.flag,mulVec_mem_push_iff (V.P _).isUnit] at h
    exact le_of_not_gt fun a => one_ne_zero (unit.symm.trans (h i a))
  · by_contra! he
    have h : (V.P x).val *ᵥ e ∈ V.flag x 2 :=
      mulVec_mem_push _ (PolarizedFlagFrame.single_mem_standardFiltration i (by omega))
    rw [hi,Submodule.mem_bot] at h
    have z : e = 0 := (minj_gl (V.P x)) (h.trans (mulVec_zero _).symm)
    exact one_ne_zero (unit.symm.trans (congrFun z i))

namespace MarkedSmoothing
variable {X : SNC K.A} {I : Type} {z : I → (base (Sp K.A) ⟶ X.U)} {N k : ℕ}
    {Z Y : MarkedSmoothing X z N}

theorem Source.grade_bounds [Geo.Mixed] {V : Coeff Y.C.star.U.H (Fin k)} (h : Z.Source Y V)
    (i : Fin k) : 0 ≤ V.grade i ∧ V.grade i ≤ 1 := by
  obtain ⟨f,_,Q,_,_,disp,rep⟩ := h
  have b := disp.bounds (f.lift Y.C.star.U.H.zero)
  refine coeff_grades Y.C.star.U.H.zero ?_ ?_ i
  · rw [rep.flag]; exact b.1
  · rw [rep.flag]; exact b.2

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.Source.grade_bounds
