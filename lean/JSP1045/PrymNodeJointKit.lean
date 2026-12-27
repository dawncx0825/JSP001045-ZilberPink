import JSP1045.PrymNodeCriterion

/-! A common choice of small radii for a finite system of path tests. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near.Vary
open scoped unitInterval
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {q : ℂ × I → (Sp C.Y.A).pt ℂ}
    {y : (Sp C.Y.A).pt ℂ}

lemma flip_involutive : Function.Involutive F.totalFlip := by
  intro x
  change F.D.universal.deck.pt (F.D.universal.deck.pt x) = x
  erw [← pt.pt_comp,F.D.universal.deck_sq,pt.pt_id] <;> rfl

def Realized (q : ℂ × I → (Sp C.Y.A).pt ℂ) (a : PathTest (F.curve.X.pt ℂ)) : Prop :=
  (∀ x, F.totalTime x = 0 → F.curve.π.pt x = q (0,0) → ¬ F.nodalPoint x →
    ∀ T : StripChart F.totalTime F.curve.π.pt q x,
      HolAt (T.lift 1) 0 → ∀ᶠ R in 𝓝[>] (0:ℝ), a.ordinary F.totalFlip T R) ∧
  (∀ x ∈ F.centralNodesSet q, ∀ T : BridgeChart F.totalTime F.curve.π.pt q F.totalFlip x,
      F.PathRoot T → ∀ᶠ R in 𝓝[>] (0:ℝ), a.branch T R)

theorem joint_kit [Smooth X.π] (hd : ∀ x, X.π.rdim x = 1)
    (motion : Motion (Near.time C) q y)
    {ι : Type} [Finite ι] (a : ι → PathTest (F.curve.X.pt ℂ))
    (valid : ∀ i, F.Realized q (a i)) :
    ∃ Z : LoopKit F.totalTime F.curve.π.pt q F.totalFlip (F.centralNodesSet q),
      ∀ i, (a i).passes Z := by
  let O := fun x (T : StripChart F.totalTime F.curve.π.pt q x) R =>
    ∀ i, (a i).ordinary F.totalFlip T R
  let B := fun x (T : BridgeChart F.totalTime F.curve.π.pt q F.totalFlip x) R =>
    ∀ i, (a i).branch T R
  let Z := F.loopKit O B hd motion
    (fun x t e n T h => eventually_all.mpr fun i => (valid i).1 x t e n T h)
    (fun x e T h => eventually_all.mpr fun i => (valid i).2 x e T h)
  refine ⟨Z,fun i => (a i).pass Z F.flip_involutive ?_ ?_⟩
  · exact fun _ _ _ ht => ht i
  · exact fun _ _ _ ht => ht i

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.joint_kit
