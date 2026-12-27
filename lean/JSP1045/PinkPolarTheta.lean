import JSP1045.PinkPolarPoint
import JSP1045.PinkThetaLaw

/-! Simultaneous theta multipliers for every connected mixed datum.
The characteristic-independent constants cancel within a two-block chart. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel Filter Set Topology
open JSP1045.Jacobi (Deep Principal)
attribute [local instance 100] LieRing.ofAssociativeRing

lemma theta_translate {r N : ℕ} {τ : Mat r} {u v : Vect r}
    (h : IsSiegel τ) (d : Deep N v) (l : Exponential.Siegel.Level N u) (w : Vect r) :
    thetaF u τ (v+w) = expi (v ⬝ᵥ J (Fin r) ℂ *ᵥ w) * thetaF u τ w := by
  obtain ⟨m,hm⟩ := d.integral
  have t : Exponential.Siegel.Level N v := hm ▸ level_iv m
  have e := thetaF_shift h.1 u v w
  rw [d.char l,dotProduct_add,dotProduct_add,expi_add,expi_add,dotProduct_comm (fstV v) (sndV v),
    d.fst.dot t.snd,dotProduct_comm (fstV v) (sndV u),d.fst.dot l.snd,one_mul,one_mul,one_mul] at e
  have neg : v ⬝ᵥ J (Fin r) ℂ *ᵥ w = -(w ⬝ᵥ J (Fin r) ℂ *ᵥ v) := by
    rw [pair_blocks,pair_blocks,dotProduct_comm (sndV w),dotProduct_comm (fstV w),neg_sub]
  rw [e,neg,expi_neg,expi,inv_mul_cancel_left₀ (Complex.exp_ne_zero _),add_comm]

namespace PolarOrigin
variable {m : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    (D : ∀ i, DarbouxChart (A.form i))

abbrev turn (i) (g : m.P) (x : m.dom) :=
  riff (A.form i) (O.translation p g) ((p.rep.rep g).val *ᵥ O.middle p x)

def Multiplier (N : ℕ) (g : m.P) (x : m.dom) (i : Option (m.P.n × m.P.n)) (c : ℂ) :=
  c ≠ 0 ∧ ∀ u : Vect (D i).g, Exponential.Siegel.Level N u →
    thetaF u ((D i).tau (m.act g x)) 0 = c * thetaF u ((D i).tau x) 0 ∧
    thetaF u ((D i).tau (m.act g x)) (O.w (D i) (m.act g x)) =
      expi (-(O.turn (A := A) i g x)) * c * thetaF u ((D i).tau x) (O.w (D i) x)

theorem multipliers (N : ℕ) (hN : N ≠ 0) {U : Set m.P.af} (hu : U ∈ 𝓝 1) :
    ∃ K : m.Level, DefinedOver.LevelNeat K.val ∧ (K.val : Set m.P.af) ⊆ U ∧
      ∀ g ∈ m.Gamma K, (∀ i j, expi (O.centralShift g i j) = 1) ∧
        ∀ x : m.dom, ∃ c : Option (m.P.n × m.P.n) → ℂ, ∀ i, O.Multiplier D N g x i (c i) := by
  obtain ⟨K,nk,hk,e⟩ := O.theta_level D N hN hu
  refine ⟨K,nk,hk,?_⟩
  intro g hg
  obtain ⟨h,s⟩ := e g hg
  constructor
  · intro i j
    obtain ⟨a,eq⟩ := h i j
    rw [eq,expi_two_int]
  intro x
  apply Classical.skolem.mp
  intro i
  obtain ⟨v,P,hv,eP,hl,period⟩ := s i
  have d : Deep N ((D i).right *ᵥ O.translation p g) := ⟨v,hv⟩
  have t : Principal N P := hl
  have hp : IsSiegel ((D i).tau (m.act g x)) := (D i).siegel (A.pos i _)
  have pe : P.act ((D i).tau (m.act g x)) = (D i).tau x := by
    rw [DarbouxChart.tau,period,← Gamma.mul_act _ _ ((D i).siegel (A.pos i x)),
      inv_mul_cancel,Gamma.one_act]
  obtain ⟨c,hc,k⟩ := t.formula hp
  refine ⟨c,hc,fun u l => ?_⟩
  have kh := k u l
  rw [pe] at kh
  constructor
  · simpa only [mulVec_zero] using kh 0
  have act : P.mx ℂ *ᵥ O.w (D i) x = (D i).right *ᵥ ((p.rep.rep g).val *ᵥ O.middle p x) := by
    rw [w,eP,DarbouxChart.linear,mulVec_mulVec,mulVec_mulVec,
      Matrix.mul_assoc _ (D i).left (D i).right,(D i).left_right,Matrix.mul_one]
  rw [O.w_action (D i) (m.Gamma_moves K hg) eP,theta_translate hp d l,kh,
    ← mul_assoc,turn,(D i).riff_eq,neg_neg,act]


/-- Both blocks use the same characteristic index (u,v), independently chosen. -/
def rawBlock (j k : m.P.n) (x : m.dom) (u v : Vect (D none).g) : Bool → ℂ
  | false => thetaF u ((D none).tau x) (O.w (D none) x) *
      thetaF v ((D (some (j,k))).tau x) 0
  | true => expi (O.center x j k) *
      thetaF v ((D (some (j,k))).tau x) (O.w (D (some (j,k))) x) *
      thetaF u ((D none).tau x) 0

lemma raw_law {N : ℕ} {g : m.P} {x : m.dom}
    {c : Option (m.P.n × m.P.n) → ℂ}
    (hg : g ∈ polarMoves m)
    (hs : ∀ j k, expi (O.centralShift g j k) = 1)
    (hc : ∀ i, O.Multiplier D N g x i (c i)) (j k : m.P.n) :
    ∃ l : ℂ, l ≠ 0 ∧ ∀ u v : Vect (D none).g,
      Exponential.Siegel.Level N u → Exponential.Siegel.Level N v →
      ∀ q, O.rawBlock D j k (m.act g x) u v q = l * O.rawBlock D j k x u v q := by
  let t := some (j,k)
  refine ⟨expi (-(O.turn (A := A) none g x)) * c none * c t,
    mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hc none).1) (hc t).1,?_⟩
  intro u v hu hv
  obtain ⟨u₀,u₁⟩ := (hc none).2 u hu
  obtain ⟨v₀,v₁⟩ := (hc t).2 v hv
  have eq : expi (O.center (m.act g x) j k) * expi (-(O.turn (A := A) t g x)) =
      expi (O.center x j k) * expi (-(O.turn (A := A) none g x)) := by
    rw [← expi_add,O.move_cell A hg,← expi_add]
    change expi (O.centralShift g j k + O.center x j k +
      (O.turn (A := A) t g x - O.turn (A := A) none g x) + -O.turn (A := A) t g x) = _
    rw [show O.centralShift g j k + O.center x j k +
      (O.turn (A := A) t g x - O.turn (A := A) none g x) + -O.turn (A := A) t g x =
      O.centralShift g j k + (O.center x j k + -O.turn (A := A) none g x) by abel,
      expi_add,hs,one_mul]
  rintro (_|_)
  · change thetaF _ _ _ * thetaF v ((D t).tau _) _ = _
    rw [u₁,v₀,rawBlock]; unfold t; ring
  · change expi _ * thetaF v ((D t).tau _) (O.w (D t) _) * thetaF _ _ _ = _
    rw [v₁,u₀,← mul_assoc (expi _) _ (thetaF v _ _),← mul_assoc (expi _) _ (c t),
      eq,rawBlock]; unfold t; ring

end PolarOrigin
#print axioms theta_translate
#print axioms PolarOrigin.multipliers
#print axioms PolarOrigin.raw_law
end JSP1045.PinkBridge
