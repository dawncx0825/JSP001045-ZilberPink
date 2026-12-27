import JSP1045.PrymNearSpec

/-! Local coordinates for lifting closed paths across a smoothing.
The maps are only used near the centers. -/
noncomputable section
namespace JSP1045.Prym.Near
open Filter _root_.Topology

variable {X : Type} [TopologicalSpace X]

structure LoopChart (p : C(X,ℂ)) (x : X) where
  lift : ℂ × ℂ → X
  inv : X → ℂ × ℂ
  center : lift 0 = x
  cont : ∀ᶠ z in 𝓝 0, ContinuousAt lift z
  back : ∀ᶠ w in 𝓝 x, ContinuousAt inv w
  left : ∀ᶠ z in 𝓝 0, inv (lift z) = z
  right : ∀ᶠ w in 𝓝 x, lift (inv w) = w

structure StripChart (p : C(X,ℂ)) (x : X) extends LoopChart p x where
  time : ∀ᶠ z in 𝓝 0, p (lift z) = z.2

structure BridgeChart (p : C(X,ℂ)) (d : C(X,X)) (x : X) extends LoopChart p x where
  time : ∀ᶠ z in 𝓝 0, p (lift z) = z.1*z.2
  deck : ∀ᶠ z in 𝓝 0, lift z.swap = d (lift z)

end JSP1045.Prym.Near
