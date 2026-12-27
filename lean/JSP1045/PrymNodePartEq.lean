import JSP1045.PrymLoopVaryParts
import JSP1045.PrymNeckChord
import JSP1045.PrymNodeFlatRead

/-! Values at the final axis, uniformly before or after a deck map. -/
noncomputable section
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set
open scoped unitInterval
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X,ℂ)} {d : C(X,X)}
    {base : X → B} {q : ℂ × I → B} {x : X}
    (j : X → X) (T : StripChart p base q x) (U : BridgeChart p base q d x)
    (l w : ℝ × I → ℂ) (r ε : ℝ) (i : I)

lemma ordinary_end :
    j (regularPart T l w (ε,1) i) =
      (j ∘ T.lift 1) (Neck.chord (l (ε,1)) (w (ε,1)) ((ε:ℂ)^2) i) := rfl

lemma half_end : j (halfPart U r (ε,1) i) =
    (j ∘ U.lift 1) (Neck.pt ε (Path.segment ε r i)) := by
  simp [halfPart,Path.segment_apply,AffineMap.lineMap_apply_module]

lemma circle_end : j (circlePart U (ε,1) i) =
    (j ∘ U.lift 1) (Neck.mid ε (Path.segment 0 (2 * Real.pi) i)) := by
  simp [circlePart,Path.segment_apply,AffineMap.lineMap_apply_module,mul_comm]

lemma half_central : j (halfPart U r (0,1) i) =
    (j ∘ U.lift 1) (Neck.chord 0 r 0 i) := by
  simp [halfPart,Neck.pt,Neck.chord]

lemma circle_central : j (circlePart U (0,1) i) = j x := by
  have e : Neck.mid 0 (2 * Real.pi * (i:ℝ)) = (0:ℂ × ℂ) := by
    ext <;> simp [Neck.mid]
  unfold circlePart
  change j (U.lift 1 (Neck.mid 0 (2 * Real.pi * (i:ℝ)))) = _
  rw [e,U.center]

lemma final_slice : Tendsto (fun z : ℂ × ℂ => (z,(1:I))) (𝓝 0) (𝓝 (0,1)) :=
  tendsto_id.prodMk_nhds tendsto_const_nhds

theorem strip_end : (∀ᶠ z in 𝓝 (0 : ℂ × ℂ), p (T.lift 1 z) = z.2) ∧
    ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), base (T.lift 1 z) = q (z.2,1) :=
  ⟨final_slice.eventually (T.time 1),final_slice.eventually (T.project 1)⟩

theorem bridge_end : (∀ᶠ z in 𝓝 (0 : ℂ × ℂ), p (U.lift 1 z) = z.1*z.2) ∧
    (∀ᶠ z in 𝓝 (0 : ℂ × ℂ), base (U.lift 1 z) = q (z.1*z.2,1)) ∧
    ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), U.lift 1 z.swap = d (U.lift 1 z) :=
  ⟨final_slice.eventually (U.time 1),final_slice.eventually (U.project 1),
    final_slice.eventually (U.deck 1)⟩

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.bridge_end
