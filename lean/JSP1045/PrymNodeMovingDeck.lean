import JSP1045.PrymNodeMoving

/-! The local inverse respects the prescribed involution and the
parameter, including when the parameter moves during a homotopy. -/
noncomputable section
set_option maxHeartbeats 295000
namespace JSP1045.Prym.Near.Vary
open OAI.NumberTheory.Transcendence Analytic
open Filter Topology Function
open scoped unitInterval
local notation "D" => ℂ × ℂ
variable {X B A : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace B] [Plots B]
    [TopologicalSpace A] [Plots A]
    {τ : B → ℂ} {q : ℂ × I → B} {x : X} {base : X → B} {r : B → A}
    {p : C(X,ℂ)} {e : X → D} {d : C(X,X)}
    (π : Continuous base) (eq : ∀ u, p u = τ (base u))
    (h : Motion τ q (base x)) (ax : HolIsoAt (fun u => (r u,τ u)) (base x))
    (he : HolIsoAt (fun u => (r (base u),e u)) x) (hz : e x = 0)

include π eq h ax he hz in
theorem bridge (tm : ∀ᶠ u in 𝓝 x, p u = (e u).1 * (e u).2)
    (dx : d x = x) (dp : ∀ u, base (d u) = base u)
    (de : ∀ u, e (d u) = (e u).swap) :
    ∃ c : BridgeChart p base q d x, c.inv = e ∧ HolAt (c.lift 1) 0 := by
  obtain ⟨c,ce,ch,ct,cp⟩ := moving_inverse (m := fun z => z.1*z.2) π eq h ax he hz
    (regAt_fst.mul regAt_snd) (zero_mul _) tm
  subst e
  refine ⟨⟨c,ct,cp,?_⟩,rfl,ch⟩
  intro i
  let L := fun z : D × I => c.lift z.2 z.1
  have t : Tendsto L (𝓝 ((0:D),i)) (𝓝 x) := by
    have t' : Tendsto L (𝓝 ((0:D),i)) (𝓝 (c.lift i 0)) := (c.cont i).self_of_nhds
    rwa [c.center] at t'
  have t' := (d.continuous.tendsto x).comp t
  rw [dx] at t'
  have k : Tendsto (fun z => (d (L z),z.2)) (𝓝 ((0:D),i)) (𝓝 (x,i)) :=
    t'.prodMk_nhds continuousAt_snd
  filter_upwards [k.eventually (c.right i),c.left i,ct i,cp i] with z rz lz tz pz
  have ed : p (d (L z)) = p (L z) := by rw [eq,dp,← eq]
  have w : base (d (L z)) = q (p (d (L z)),z.2) := by
    rw [dp,ed]
    unfold L
    rw [tz,pz]
  have a : c.lift z.2 (c.inv (d (L z))) = d (L z) := rz w
  rw [de,show c.inv (L z) = z.1 from lz] at a
  exact a

include π eq h ax he hz in
theorem strip (tm : ∀ᶠ u in 𝓝 x, p u = (e u).2) :
    ∃ c : StripChart p base q x, c.inv = e ∧ HolAt (c.lift 1) 0 := by
  obtain ⟨c,ce,ch,ct,cp⟩ := moving_inverse (m := Prod.snd) π eq h ax he hz regAt_snd rfl tm
  exact ⟨⟨c,ct,cp⟩,ce,ch⟩

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.bridge
