import JSP1045.PinkThetaImmersion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace JSP1045.PinkBridge
open OAI.NumberTheory.Transcendence Analytic Filter Topology
variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [Plots X] [Plots Y] [Plots Z] [Plots W]
    {f : X → Y} {a : X → Z} {b : X → W} {x : X}

def Reads (f : X → Y) (x : X) (a : X → Z) : Prop :=
  ∃ r : Y → Z, HolAt r (f x) ∧ r ∘ f =ᶠ[𝓝 x] a

namespace Reads
theorem identity (f : X → Y) (x : X) : Reads f x f := ⟨id,regAt_id,.rfl⟩

theorem comp (ha : Reads f x a) {q : Z → W} (hq : HolAt q (a x)) :
    Reads f x (q ∘ a) := by
  obtain ⟨r,h,e⟩ := ha
  refine ⟨q ∘ r,RegAt.comp ?_ h,e.fun_comp q⟩
  rwa [show r (f x) = a x from e.self_of_nhds]

theorem pair (ha : Reads f x a) (hb : Reads f x b) :
    Reads f x (fun y => (a y,b y)) := by
  obtain ⟨r,h,e⟩ := ha
  obtain ⟨s,k,d⟩ := hb
  exact ⟨fun y => (r y,s y),h.prodMk k,(e.and d).mono fun _ hv => Prod.ext hv.1 hv.2⟩

theorem recover {b' : Z → W} (ha : Reads f x (b' ∘ a)) (hb : HolImmersionAt b' (a x))
    (c : ContinuousAt a x) : Reads f x a := by
  obtain ⟨r,h,e⟩ := hb.exists_retract
  obtain ⟨s,k,d⟩ := ha.comp h
  exact ⟨s,k,d.trans (e.comp_tendsto c)⟩

theorem immersion (ha : Reads f x a) (hf : HolAt f x) (hi : HolImmersionAt a x) :
    HolImmersionAt f x := by
  obtain ⟨r,h,e⟩ := ha
  exact HolImmersionAt.of_comp h hf (hi.congr e.symm)

theorem family {I : Type} [Finite I] {z : X → I → Z}
    (h : ∀ i, Reads f x (fun y => z y i)) : Reads f x z := by
  choose r hr er using h
  exact ⟨fun y i => r i y,regAt_pi.mpr hr,(eventually_all.mpr er).mono fun _ h => funext h⟩

theorem mul {a b : X → ℂ} (ha : Reads f x a) (hb : Reads f x b) :
    Reads f x (fun y => a y * b y) :=
  (ha.pair hb).comp (q := fun w => w.1 * w.2) (regAt_fst.mul regAt_snd)

theorem div {a b : X → ℂ} (ha : Reads f x a) (hb : Reads f x b) (hn : b x ≠ 0) :
    Reads f x (fun y => a y / b y) :=
  (ha.pair hb).comp (q := fun w => w.1 / w.2) (regAt_fst.div regAt_snd hn)

end Reads
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.Reads.recover
