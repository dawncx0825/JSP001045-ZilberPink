import JSP1045.PrymNodeCriterion
import JSP1045.PrymNodePartEq

/-! Arc estimates only use the final axis. Both the given chart and
its image under the deck transformation must serve the same test. -/
noncomputable section
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set Neck
open scoped unitInterval
local notation "D" => ℂ × ℂ
variable {X B : Type}

def LineTest (P : Strip X → Prop) (F : D → X) (R : ℝ) : Prop :=
  ∀ {l w : ℝ × I → ℂ} {f : Strip X}, ContinuousAt l (0,1) → ContinuousAt w (0,1) →
    ‖l (0,1)‖ < R → ‖w (0,1)‖ < R →
    (∀ ε (i : I), f (ε,1) i = F (chord (l (ε,1)) (w (ε,1)) ((ε:ℂ)^2) i)) → P f

def NeckTest (P : Strip X → Prop) (F : D → X) (R : ℝ) : Prop :=
  (∀ {r : ℝ} {f : Strip X}, 0 < r → r < R →
    (∀ ε (i : I), f (ε,1) i = F (Neck.pt ε (Path.segment ε r i))) → P f) ∧
  (∀ {f : Strip X}, 0 < R →
    (∀ ε (i : I), f (ε,1) i = F (mid ε (Path.segment 0 (2 * Real.pi) i))) → P f)

variable [TopologicalSpace X] [TopologicalSpace B]
    {p : C(X,ℂ)} {d : C(X,X)} {base : X → B} {q : ℂ × I → B} {x : X}
    {R : ℝ} {a : PathTest X}

theorem ordinary_of_tests {T : StripChart p base q x}
    (h : x ∈ a.window → LineTest a.check (T.lift 1) R ∧
      LineTest a.check (d ∘ T.lift 1) R) : a.ordinary d T R := by
  intro hx l w hl hw el ew
  obtain ⟨j,k⟩ := h hx
  exact ⟨j hl hw el ew (ordinary_end id T l w),k hl hw el ew (ordinary_end d T l w)⟩

theorem branch_of_tests {T : BridgeChart p base q d x}
    (h : x ∈ a.window → NeckTest a.check (T.lift 1) R ∧
      NeckTest a.check (d ∘ T.lift 1) R) : a.branch T R := by
  intro hx
  obtain ⟨j,k⟩ := h hx
  exact ⟨fun r hr sr => ⟨j.1 hr sr (half_end id T r),k.1 hr sr (half_end d T r)⟩,
    fun hr => ⟨j.2 hr (circle_end id T),k.2 hr (circle_end d T)⟩⟩

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.branch_of_tests
