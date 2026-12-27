import JSP1045.PrymDivClockCut
import JSP1045.PrymDivTateRow

/-! The local comparison for the Tate quotient, before connecting
different rays. It is invariant under positive reparametrization. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open Matrix Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Coefficients LegendreFamily
open FlagGeneration.CurveDetection
open scoped unitInterval Matrix.Norms.Operator
local notation "tail" => 𝓝[>] (0:I)
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable [Current] {S U : Hall} {e : Edge S.A U.A}

structure TateMark (L : Coeff U Ix) (s : S.Mark) (a : MarkedRay U e (S.loc s).toRingHom)
    (β : Matrix Unit Ix ℚ) : Prop where
  onto : Function.Surjective β.mulVec
  cmp : Tendsto (fun i => β.map η * (L.P (a.lift i)).val) tail
    (𝓝 (tatePeriod • row))
  ar (q : S.Route (S.loc s) (S.loc s)) :
    ((Panel.tate 2 S (-1)).tr s s q).val * β.map ρ = β.map ρ * (L.tr _ _ (a.up a q)).val
  fixed : β.map ρ * (L.tr _ _ a.inertia).val = β.map ρ

private lemma same_turn {x : S.Pt} (a : MarkedRay U e x.toRingHom) (L : Coeff U Ix)
    {u : I} (h : 0 < u) :
    L.tr _ _ (RayCut.clip a u h).inertia = L.tr _ _ a.inertia := by
  have t := RayCut.same a L.toArithmeticSystem u h
  let k := RayCut.clip a u h
  have eq : k.lift 1 = a.lift u := by change a.lift (u*1) = _;rw [mul_one]
  suffices ∀ (b : U.Mark) (r : e.Runs (RayCut.short a u) x.toRingHom (U.eval b)),
      b = a.lift u → L.tr b b (e.inertia r) = L.tr _ _ a.inertia from this _ k.runs eq
  intro b _ hb
  subst b
  exact t

theorem TateMark.clip {s : S.Mark} {a : MarkedRay U e (S.loc s).toRingHom}
    {L : Coeff U Ix} {β : Matrix Unit Ix ℚ} (m : TateMark L s a β) {u : I} (h : 0 < u) :
    TateMark L s (RayCut.clip a u h) β where
  onto := m.onto
  cmp := m.cmp.comp (RayCut.clip_limit h)
  ar q := by
    rw [RayCut.clip_up a L.toArithmeticSystem u h q]
    exact m.ar q
  fixed := by rw [same_turn];exact m.fixed

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.TateMark.clip
