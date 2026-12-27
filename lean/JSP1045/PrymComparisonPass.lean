import JSP1045.PrymFocusComparison
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitMorphism

/-! An edge comparison is functorial in a quotient of the target
panel and under an arbitrary Cartesian change of the free base. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.CurveDetection
open Tangent Transport
variable [Current] {S T U D : Hall} {m n k : Type}
    [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]

def postLink {e : Edge D.A U.A} {j : Hom S D} {L : Coeff U n}
    {V : Panel 2 S m} {W : Panel 2 S k} (h : Link e L j V) (q : V.Map W) (epi : q.Epi) :
    Link e L j W where
  dR := q.dR * h.dR
  filt s p := by
    rw [Matrix.map_mul,← Matrix.mul_assoc,q.comm,Matrix.mul_assoc,mulVecLin_mul,Submodule.map_comp]
    exact (Submodule.map_mono (h.filt s p)).trans ((q.morph s).map_F p)
  β s a := q.β * h.β s a
  onto s a := msurj_mul epi (h.onto s a)
  ar s t a b r := by
    rw [Matrix.map_mul,Matrix.map_mul,← Matrix.mul_assoc,q.ar,Matrix.mul_assoc,
      h.ar _ _ _ b,← Matrix.mul_assoc]
  cmp s a := by
    rw [Matrix.map_mul,Matrix.map_mul,← Matrix.mul_assoc,q.comm,Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
    exact converges_mul tendsto_const_nhds (h.cmp s a)
  turn s a T ht := by
    obtain ⟨turn,wt⟩ := h.turn s a T ht
    refine ⟨by rw [Matrix.mul_assoc,turn],fun i => ?_⟩
    rw [Matrix.map_mul,mulVecLin_mul,Submodule.map_comp]
    exact (Submodule.map_mono (wt i)).trans ((q.morph s).map_W _)

namespace Comparison
variable {b : CurveInduction S} {V : Panel 2 S m} {L L' : Coeff b.star.U.H n}

theorem epi (cmp : Comparison V b L) {W : Panel 2 S k} (q : V.Map W) (h : q.Epi) :
    Comparison W b L := by
  refine ⟨cmp.mild,?_⟩
  intro S' U e f g a op base u unit one coord
  obtain ⟨l⟩ := cmp.link S' U e f g a op base u unit one coord
  exact ⟨postLink l (q.pull g) h⟩

theorem copy (cmp : Comparison V b L) (ar : L.toArithmeticSystem = L'.toArithmeticSystem)
    (gr : L.grade = L'.grade) (per : L.P = L'.P) : Comparison V b L' := by
  refine ⟨?_,?_⟩
  · rw [← per]
    exact cmp.mild
  intro S' U e f g a op base u unit one coord
  obtain ⟨l⟩ := cmp.link S' U e f g a op base u unit one coord
  exact ⟨Bank.copyLink l (congrArg (fun X => ArithmeticSystem.pull X f) ar) gr
    (congrArg (· ∘ f.lift) per)⟩

variable {α : Type} [Fintype α] {B : FreeBase (hallChart S) α}
    {C : FreeBase (hallChart T) α} {f : Pass T S}
    {d : Hom C.Y.H B.Y.H} {a : Pass C.star.U.H B.star.U.H}
    {X : Coeff B.star.U.H n}

theorem pull (cmp : Comparison V B.toCurveInduction X) (ca : B.Cartesian f.toHom C d a) :
    Comparison (V.pull f) C.toCurveInduction (X.pull a) := by
  refine ⟨?_,?_⟩
  · intro p hp z hz y lim rat
    have h : Approach C.toCurveInduction p z y := ⟨hp,hz,lim,rat⟩
    have j := h.push (c := B.toCurveInduction) d a ca.onOpen ca.time
    exact cmp.mild _ j.cont _ j.log _ j.lim j.ratio
  intro S' U e i g r op face u unit one coord
  have onOpen : (a.comp i).ψ.comp B.star.loc.ψ = e.loc.comp (r.comp d.ψ) := by
    change (i.ψ.comp a.ψ).comp B.star.loc.ψ = _
    have eq : a.ψ.comp B.star.loc.ψ = C.star.loc.ψ.comp d.ψ := congrArg Hom.ψ ca.onOpen
    rw [RingHom.comp_assoc,eq,← RingHom.comp_assoc,op,RingHom.comp_assoc]
  have onFace : (f.comp g).ψ = (e.base.comp (r.comp d.ψ)).comp B.x.ψ := by
    change g.ψ.comp f.ψ = _
    rw [face,RingHom.comp_assoc,ca.square.square.comm]
    simp only [RingHom.comp_assoc]
  have time : e.t = (r.comp d.ψ) B.t * u := by rw [RingHom.comp_apply,ca.time]; exact coord
  obtain ⟨l⟩ := cmp.link S' U e (a.comp i) (f.comp g) (r.comp d.ψ) onOpen onFace u unit one time
  rw [Panel.pull_comp] at l
  exact ⟨Bank.copyLink l (X.toArithmeticSystem.pull_comp a i) rfl rfl⟩

end Comparison
end JSP1045.Prym
#print axioms JSP1045.Prym.Comparison.epi
#print axioms JSP1045.Prym.Comparison.pull
