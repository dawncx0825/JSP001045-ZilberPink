import JSP1045.PrymNodeJointKit

/-! A proper filter on the choices of local radii. A predicate is
eventual if finitely many realizable path tests suffice for it.
This lets different columns choose different cochain representatives
before a common kit is fixed. -/
noncomputable section
set_option maxHeartbeats 140000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near.Vary Set
open scoped unitInterval
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {q : ℂ × I → (Sp C.Y.A).pt ℂ}
    {y : (Sp C.Y.A).pt ℂ}

def smallKits (q : ℂ × I → (Sp C.Y.A).pt ℂ) :
    Filter (LoopKit F.totalTime F.curve.π.pt q F.totalFlip (F.centralNodesSet q)) where
  sets := {U | ∃ (ι : Type) (_ : Finite ι) (a : ι → PathTest (F.curve.X.pt ℂ)),
    (∀ i, F.Realized q (a i)) ∧ ∀ B, (∀ i, (a i).passes B) → B ∈ U}
  univ_sets := ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro U V ⟨ι,h,a,h₁,h₂⟩ g
    exact ⟨ι,h,a,h₁,fun b e => g (h₂ b e)⟩
  inter_sets := by
    rintro U V ⟨ι,fi,a,h₁,h₂⟩ ⟨κ,fk,b,k₁,k₂⟩
    letI := fi
    letI := fk
    refine ⟨ι ⊕ κ,inferInstance,Sum.elim a b,?_,fun Z hz =>
      ⟨h₂ Z (fun i => hz (.inl i)),k₂ Z (fun i => hz (.inr i))⟩⟩
    rintro (i|j)
    · exact h₁ i
    · exact k₁ j

theorem smallKits_neBot [Smooth X.π] (hd : ∀ x, X.π.rdim x = 1)
    (motion : Motion (Near.time C) q y) : (F.smallKits q).NeBot := by
  rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot]
  rintro ⟨ι,fi,a,ok,h⟩
  letI := fi
  obtain ⟨Z,e⟩ := F.joint_kit hd motion a ok
  exact h Z e

variable {F} in
lemma Realized.eventual {a : PathTest (F.curve.X.pt ℂ)} (h : F.Realized q a) :
    ∀ᶠ Z in F.smallKits q, a.passes Z :=
  ⟨Unit,inferInstance,fun _ => a,fun _ => h,fun _ k => k ()⟩

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.smallKits_neBot
#print axioms JSP1045.Prym.WholeCover.Realized.eventual

