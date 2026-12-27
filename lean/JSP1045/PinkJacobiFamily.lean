import JSP1045.PinkJacobiHorizontal
import JSP1045.PinkJacobiVertical
import JSP1045.PinkJacobiProduct
import JSP1045.PinkPolarReduction
import JSP1045.PinkJacobiBranch

/-! Relative coordinates of every target, measured on the same system of
rays on the source. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink AG Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel ThetaSpace Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets
open JSP1045.Jacobi PolarOrigin
local instance : BasisBounds.{0} := Jacobi.reductionBases

variable {m n : PointedDomain} (O : PolarOrigin m) (D : Reduction m.dom)

structure Lifted : Prop where
  vert : D.vert = O.sink
  const : ∀ x z, O.T (D.horiz x z) = O.T x
  hol : ∀ x, D.n x ≠ 0 → ∀ z : ℂ, -1 < z.re → HolAt (D.horiz x) z

namespace JacobiData
variable {D O} (a : JacobiData n) (f : m.Hom n)

abbrev raw (i) := a.O.middleRaw a.D a.G i
abbrev central (l) := a.O.centerRaw a.D a.G l
abbrev wt (i) := weight a.D i
abbrev cw (l) := a.wt none * a.wt (some l)

def Fold (f : m.Hom n) (D : Reduction m.dom) :=
  ∀ x, (∀ i, ∃ s : ℂ, ‖s‖ ≤ 1 ∧ weighted (a.raw i) (a.wt i) (f.onDom x) =
      s • weighted (a.raw i) (a.wt i) (f.onDom (D.fold x))) ∧
    (∀ l, ∃ s : ℂ, ‖s‖ ≤ 1 ∧ weighted (a.central l) (a.cw l) (f.onDom x) =
      s • weighted (a.central l) (a.cw l) (f.onDom (D.fold x)))

lemma middle_control (s : Lifted O D) (b : a.Fold f D) (i) :
    ControlData D (a.raw i ∘ f.onDom) (a.wt i ∘ f.onDom) := by
  refine ⟨fun _ => weight_pos a.D i _,fun x _ _ => (b x).1 i,
    ⟨4^(a.D none).g,one_le_pow₀ (by norm_num),fun x _ ne => ?_⟩,fun x => ?_⟩
  · exact Travel.comp (a.O.middle_travel a.D a.G i (x := f.onDom x)
      (fun z => O.same_T_map a.O f (s.const x z))
      (fun z hz => (f.hol _).comp (s.hol x ne z hz)))
  · refine ⟨1,le_rfl,.of_forall fun y => Travel.comp ?_⟩
    rw [s.vert,show f.onDom ∘ O.sink y = spike (f.onDom y) (f.φ.d (O.needle y))
      from funext (O.sink_map f y)]
    exact a.O.middle_vertical_travel a.D a.G a.pure i _ (O.d_needle_mem f y)

lemma center_control (s : Lifted O D) (b : a.Fold f D) (l) :
    ControlData D (a.central l ∘ f.onDom) (a.cw l ∘ f.onDom) := by
  have pos (x) : 0 < a.cw l x := mul_pos (weight_pos a.D none x) (weight_pos a.D (some l) x)
  refine ⟨fun _ => pos _,fun x _ _ => (b x).2 l,
    ⟨(4^(a.D none).g)^2,one_le_pow₀ (one_le_pow₀ (by norm_num)),fun x _ ne => ?_⟩,fun x => ?_⟩
  · exact Travel.comp (a.O.center_travel a.D a.G l (x := f.onDom x)
      (fun z => O.same_T_map a.O f (s.const x z))
      (fun z hz => (f.hol _).comp (s.hol x ne z hz)))
  · let c := fun y => Real.exp |rate l (f.φ.d (O.needle y))|
    have hc : Continuous c := (cost_continuous l).comp (O.continuous_d_needle f)
    refine ⟨c x + 1,le_add_of_nonneg_left (Real.exp_pos _).le,?_⟩
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
      (show c x < c x + 1 by linarith))] with y hy
    apply Travel.comp
    rw [s.vert,show f.onDom ∘ O.sink y = spike (f.onDom y) (f.φ.d (O.needle y))
      from funext (O.sink_map f y)]
    exact (a.O.vertical_center a.D a.G a.pure l _ (O.d_needle_mem f y)
      (O.d_needle_neg f y)).mono (le_of_lt hy) fun z => (pos z).le

theorem fibre_display (s : Lifted O D) (b : a.Fold f D) :
    Nonempty (Display D (a.O.fibre a.D a.G ∘ f.onDom)) := by
  have hol (x) := (a.O.hol_jacobi a.D a.G (f.onDom x)).comp (f.hol x)
  refine ⟨⟨_,Subtype.val,imm_val,Presentation.pair (Presentation.pi (fun i => ?_))
    (Presentation.pi (fun l => ?_))⟩⟩
  · exact Presentation.cp (a.middle_control f s b i) (fun x => (hol x).fst.apply i)
      (fun x => a.O.rep_middleRaw a.D a.G i (f.onDom x))
      (((Complex.continuous_ofReal.comp ((continuous_weight a.D i).comp f.cont)).smul
        ((a.O.continuous_middleRaw a.D a.G i).comp f.cont)).norm)
  · exact Presentation.cp (a.center_control f s b l) (fun x => (hol x).snd.apply l)
      (fun x => a.O.rep_centerRaw a.D a.G l (f.onDom x))
      (((Complex.continuous_ofReal.comp (((continuous_weight a.D none).mul (continuous_weight a.D (some l))).comp f.cont)).smul
        ((a.O.continuous_centerRaw a.D a.G l).comp f.cont)).norm)

end JacobiData
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.JacobiData.fibre_display
