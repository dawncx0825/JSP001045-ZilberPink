import JSP1045.PrymLoopVary

/-! Compactness in the homotopy parameter gives uniform inverse and
continuity statements. -/
noncomputable section
set_option maxHeartbeats 170000
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set
open scoped unitInterval

lemma uniformly {X : Type} [TopologicalSpace X] {x : X} {P : X → I → Prop}
    (h : ∀ i : I, ∀ᶠ z in 𝓝 (x,i), P z.1 z.2) : ∀ᶠ y in 𝓝 x, ∀ i, P y i :=
  (isCompact_univ.eventually_forall_of_forall_eventually
    (P := P) (fun i _ => h i)).mono fun _ k i => k i trivial

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X,ℂ)}
  {base : X → B} {q : ℂ × I → B} {x : X} {U : Set X}

namespace LoopChart
variable (T : LoopChart p base q x)
lemma uniformRight : ∀ᶠ y in 𝓝 x, ∀ h, base y = q (p y,h) → T.lift h (T.inv y) = y :=
  uniformly T.right
lemma uniformLeft : ∀ᶠ z in 𝓝 0, ∀ h, T.inv (T.lift h z) = z :=
  uniformly T.left
lemma uniformCont : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ∀ h,
    ContinuousAt (fun a : (ℂ × ℂ) × I => T.lift a.2 a.1) (z,h) :=
  uniformly T.cont
lemma near (V : Set X) (h : V ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ∀ t, T.lift t z ∈ V := by
  apply uniformly
  intro i
  apply (T.cont i).self_of_nhds.preimage_mem_nhds
  change V ∈ 𝓝 (T.lift i 0)
  rw [T.center]
  exact h

lemma inv_center : T.inv x = 0 := by
  simpa only [T.center] using T.uniformLeft.self_of_nhds 0

lemma zero_same (hq : ∀ i, q (0,i) = q (0,0)) :
    ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ∀ h, p (T.lift h z) = 0 →
      base (T.lift h z) = q (0,h) → T.lift h z = T.lift 0 z := by
  filter_upwards [T.uniformLeft,T.near _ T.uniformRight] with z hz h
  intro i t b
  have e := h i 0 (by rw [t,b,hq i])
  rw [hz i] at e
  exact e.symm
end LoopChart

variable {d : C(X,X)}
lemma BridgeChart.box (T : BridgeChart p base q d x) (hq : ∀ i, q (0,i) = q (0,0))
    (o : IsOpen U) (u : x ∈ U) :
    ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ∀ h,
      ContinuousAt (fun a : (ℂ × ℂ) × I => T.lift a.2 a.1) (z,h) ∧
      p (T.lift h z) = z.1*z.2 ∧ base (T.lift h z) = q (z.1*z.2,h) ∧
      T.lift h z ∈ U ∧ T.lift h z.swap = d (T.lift h z) ∧
      (z.1*z.2 = 0 → T.lift h z = T.lift 0 z) := by
  filter_upwards [T.uniformCont,uniformly (P := fun z h => p (T.lift h z) = z.1*z.2) T.time,
    uniformly (P := fun z h => base (T.lift h z) = q (z.1*z.2,h)) T.project,
    T.near U (o.mem_nhds u),uniformly (P := fun z h => T.lift h z.swap = d (T.lift h z)) T.deck,
    T.zero_same hq] with z c t b m a fix
  intro i
  exact ⟨c i,t i,b i,m i,a i,fun h => fix i ((t i).trans h) (by rw [b i,h])⟩

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.BridgeChart.box
