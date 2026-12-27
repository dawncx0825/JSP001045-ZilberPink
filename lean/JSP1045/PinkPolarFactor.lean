import JSP1045.PinkPolarForms
import JSP1045.PinkThetaNorm
import JSP1045.PinkThetaScale

/-! The absolute automorphy factors of the raw vectors can be absorbed
into positive continuous fourth roots of Siegel heights. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open AlgebraicGeometry.PSpace Exponential.Siegel ThetaSpace Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets ComplexConjugate
open JSP1045.Jacobi

namespace PolarOrigin
variable {m : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    (D : ∀ i, DarbouxChart (A.form i)) [BasisBounds.{0}] (G : Grid (D none).g)

lemma turn_im {g : m.P} (h : g ∈ m.moves) (a : g ∈ m.P.pts ℚ)
    (i : Option (PairIndex m)) (x : m.dom) :
    (O.turn (A := A) i g x).im = 0 := by
  have tr := (O.rational p a).1 cc (.rat _)
  have e : twist cc ((p.rep.rep g).val *ᵥ O.middle p x) = (p.rep.rep g).val *ᵥ O.middle p x := by
    have q : (p.rep.rep g).val *ᵥ O.middle p x = O.middle p (m.act g x) - O.translation p g := by
      rw [O.move_middle p h,add_sub_cancel_left]
    rw [q,twist_sub,tr,O.middle_real p _ cc MixedTate.Jets.fixes_cc]
  have t : conj (O.turn (A := A) i g x) = O.turn (A := A) i g x := by
    have dot (v w : p.n → ℂ) : twist cc (v ⬝ᵥ w) = twist cc v ⬝ᵥ twist cc w :=
      cc.toRingHom.map_dotProduct v w
    change twist cc (O.turn (A := A) i g x) = _
    rw [turn,riff,toBilin'_apply',dot,twist_matrix_mulVec,e,tr,(A.pos i x).bow.rat cc (.rat _)]
  have b := congrArg Complex.im t
  rw [Complex.conj_im] at b
  linarith

lemma turn_norm {g : m.P} (h : g ∈ m.moves) (a : g ∈ m.P.pts ℚ)
    (i : Option (PairIndex m)) (x : m.dom) :
    ‖expi (-(O.turn (A := A) i g x))‖ = 1 := by
  have u := O.turn_im (A := A) h a i x
  rw [expi,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,u]

def weight (i : Option (PairIndex m)) (x : m.dom) : ℝ :=
  Jacobi.scale ((D i).tau x)

lemma weight_pos (i) (x : m.dom) : 0 < weight D i x :=
  scale_pos ((D i).siegel (A.pos i x))

lemma weight_four (i) (x : m.dom) : weight D i x ^ 4 = ht ((D i).tau x) :=
  scale_four ((D i).siegel (A.pos i x))

lemma continuous_weight (i) : Continuous (weight D i) :=
  (continuous_ht.comp (continuous_iff_continuousAt.mpr fun x =>
    ((D i).hol_tau x).continuousAt)).sqrt.sqrt

theorem factor_level {U : Set m.P.af} (hu : U ∈ 𝓝 1) :
    ∃ K : m.Level, DefinedOver.LevelNeat K.val ∧ (K.val : Set m.P.af) ⊆ U ∧
      ∀ g ∈ m.Gamma K, ∀ x : m.dom,
        (∀ i, ∃ c : ℂ, weight D i (m.act g x) * ‖c‖ = weight D i x ∧
          O.middleRaw D G i (m.act g x) = c • O.middleRaw D G i x) ∧
        (∀ l, ∃ c : ℂ, weight D none (m.act g x) * weight D (some l) (m.act g x) * ‖c‖ =
          weight D none x * weight D (some l) x ∧
          O.centerRaw D G l (m.act g x) = c • O.centerRaw D G l x) := by
  obtain ⟨J,-,s,d⟩ := O.theta_level D G.L G.level_ne hu
  obtain ⟨K,nk,kj,e⟩ := O.multipliers D G.L G.level_ne
    (J.property.2.mem_nhds J.val.one_mem)
  refine ⟨K,nk,kj.trans s,?_⟩
  intro g hg x
  have h := neat_polar m K nk hg
  obtain ⟨hg₁,hg₂,hg₃⟩ := (mem_Gamma g).mp hg
  obtain ⟨hs,r⟩ := e g hg
  obtain ⟨c,hc⟩ := r x
  have gm := (d g ((mem_Gamma g).mpr ⟨hg₁,hg₂,kj hg₃⟩)).2
  have hwt (i) : weight D i (m.act g x) * ‖c i‖ = weight D i x := by
    obtain ⟨_,P,_,_,_,pact⟩ := gm i
    have ha := (D i).siegel (A.pos i (m.act g x))
    have u : P.act ((D i).tau (m.act g x)) = (D i).tau x := by
      rw [DarbouxChart.tau,pact,← Gamma.mul_act _ _ ((D i).siegel (A.pos i x)),
        inv_mul_cancel,Gamma.one_act]
    have r := common_norm G P ha u (c := c i) (fun v hv => ((hc i).2 v hv).1)
    rw [mul_comm]
    exact (scale_mul ha ((D i).siegel (A.pos i x)) r).symm
  constructor
  · intro i
    refine ⟨expi (-(O.turn (A := A) i g x)) * c i,?_,funext fun j =>
      ((hc i).2 _ (G.level j)).2⟩
    rw [norm_mul,O.turn_norm hg₁ hg₂,one_mul,hwt]
  · intro l
    let a := expi (-(O.turn (A := A) none g x)) * c none * c (some l)
    refine ⟨a,?_,?_⟩
    · rw [show ‖a‖ = ‖c none‖ * ‖c (some l)‖ by
            simp only [a,norm_mul,O.turn_norm hg₁ hg₂,one_mul],
        mul_mul_mul_comm,hwt,hwt]
    · have eq : expi (O.center (m.act g x) l.1 l.2) *
            expi (-(O.turn (A := A) (some l) g x)) =
          expi (O.center x l.1 l.2) * expi (-(O.turn (A := A) none g x)) := by
        rw [← expi_add,O.move_cell A h,← expi_add]
        change expi (O.centralShift g l.1 l.2 + O.center x l.1 l.2 +
          (O.turn (A := A) (some l) g x - O.turn (A := A) none g x) +
          -O.turn (A := A) (some l) g x) = _
        rw [show O.centralShift g l.1 l.2 + O.center x l.1 l.2 +
          (O.turn (A := A) (some l) g x - O.turn (A := A) none g x) +
          -O.turn (A := A) (some l) g x = O.centralShift g l.1 l.2 +
            (O.center x l.1 l.2 + -O.turn (A := A) none g x) by abel,expi_add,hs,one_mul]
      funext j
      obtain ⟨b,u,v⟩ := j
      obtain ⟨u₀,u₁⟩ := (hc none).2 _ (G.level u)
      obtain ⟨v₀,v₁⟩ := (hc (some l)).2 _ (G.level v)
      change O.rawBlock D l.1 l.2 (m.act g x) u.val.vec v.val.vec b =
        a * O.rawBlock D l.1 l.2 x u.val.vec v.val.vec b
      cases b
      · change thetaF _ _ _ * thetaF v.val.vec ((D (some l)).tau _) _ = _
        rw [u₁,v₀,rawBlock]; unfold a; ring
      · change expi _ * thetaF v.val.vec ((D (some l)).tau _) (O.w (D (some l)) _) * thetaF _ _ _ = _
        rw [v₁,u₀,← mul_assoc (expi _) _ (thetaF v.val.vec _ _),
          ← mul_assoc (expi _) _ (c (some l)),eq,rawBlock]; unfold a; ring

end PolarOrigin
#print axioms PolarOrigin.factor_level
end JSP1045.PinkBridge
