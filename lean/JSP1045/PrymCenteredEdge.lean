import JSP1045.PrymArcRechart
import JSP1045.PrymLocalPair

/-! A single arithmetic test over a fixed section gives every edge. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology FlagGeneration.CurveDetection
open scoped Matrix.Norms.Elementwise
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} {Y : Panel 2 J m}

def Single.of_equiv {z : o.ψ b.t = 0} (a : Single (b := b) o z V Y) (eq : ∀ s t e, V.P t = GeneralLinearGroup.map (algebraMap ℚ ℂ) (V.shift s t e) * V.P s)
    (c : Continuous Y.P) {g : Pass J S} (r : b.x.comp o = g.toHom) :
    Section (b := b) o z V Y where
  dR := a.dR
  filt := a.filt
  img := a.img
  onto := a.onto
  weight := a.weight
  ar s t p := by
    obtain ⟨v⟩ := basic_exists o z (J.loc s)
    obtain ⟨w⟩ := basic_exists o z (J.loc t)
    exact ⟨basicArc r v,basicArc r w,of_anchor z r a.img eq (cont_product c a.dR)
      Y.toArithmeticSystem a.u a.test s t _ _ p⟩

end JSP1045.Prym.Bank

namespace JSP1045.Prym.LogChange
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart Filter _root_.Topology FlagGeneration.CurveDetection
open scoped Kronecker
variable [Current] {S T : Hall} {α : Type} [Fintype α]
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {f : Pass T L.J} {C : FreeBase (hallChart T) α} {d : Hom C.Y.H L.C.Y.H}
    {a : Pass C.star.U.H L.C.star.U.H} (ca : L.C.Cartesian f.toHom C d a)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)} {Y : Panel 2 T m}

lemma zero_comp {j : Hom L.J B.Y.H} (z : j.ψ B.t = 0) (f : Pass T L.J) :
    (j.comp f.toHom).ψ B.t = 0 := by rw [Hom.comp_ψ,RingHom.comp_apply,z,map_zero]

def Focus (j : Hom L.J B.Y.H) : Prop :=
  B.x.comp j = L.u.toHom ∧ j.ψ B.t = 0 ∧
    ∀ {A : Hall} (p : Hom A L.C.Y.H), p.ψ L.C.t = 0 →
      L.d.comp p = j.comp (L.C.x.comp p)

include ca in
theorem edges_of_one (focus : L.Focus j)
    (gv : V.Good) (gw : W.Good) (c : Continuous Y.P)
    (single : Bank.Single (b := B.toCurveInduction) (j.comp f.toHom)
      (L.zero_comp focus.2.1 f) (R.pair W) Y)
    (D : GL (n × Fin 2) C.star.U.A)
    (e : ∀ x, (((((V.tensor W).plus.pull L.a).pull a).basisChange D).P x).val =
      tatePeriod⁻¹ • (R.period (L.a.lift (a.lift x)) ⊗ₖ (W.P (L.a.lift (a.lift x))).val)) :
    Edges Y C.toCurveInduction ((((V.tensor W).plus.pull L.a).pull a).basisChange D) := by
  have eq : B.x.comp (j.comp f.toHom) = (L.u.comp f).toHom := by
    rw [← Hom.comp_assoc,focus.1];rfl
  have sec := single.of_equiv (R.pair_equiv W gv gw) c (g := L.u.comp f) eq
  intro H U E i g w op face u unit one coord
  let r : Bank (D := H) (U := U) C.toCurveInduction E := ⟨i,g,w,op,face,u,unit,one,coord⟩
  have o := Bank.rechart_origin L ca r focus.2.2
  let k := Bank.link_over (r.rechart L ca) g o sec (R.pair_equiv W gv gw)
  refine ⟨Bank.copyLink k (Bank.rechart_ar L ca r _ _ rfl) rfl ?_⟩
  funext x
  apply Units.ext
  exact (R.pair_valid W (L.valid (a.lift (i.lift x)))).trans (e (i.lift x)).symm

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.edges_of_one
