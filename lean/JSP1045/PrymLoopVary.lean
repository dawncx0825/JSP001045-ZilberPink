import JSP1045.PrymLoopCharts

/-! A single local coordinate system for a whole homotopy of axes.
The section at time zero is independent of the homotopy parameter. -/
noncomputable section
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]

structure LoopChart (p : C(X,ℂ)) (base : X → B) (q : ℂ × I → B) (x : X) where
  lift : I → ℂ × ℂ → X
  inv : X → ℂ × ℂ
  center : ∀ h, lift h 0 = x
  cont : ∀ h : I, ∀ᶠ z in 𝓝 ((0 : ℂ × ℂ),h),
    ContinuousAt (fun a : (ℂ × ℂ) × I => lift a.2 a.1) z
  back : ∀ᶠ w in 𝓝 x, ContinuousAt inv w
  left : ∀ h : I, ∀ᶠ z in 𝓝 ((0 : ℂ × ℂ),h), inv (lift z.2 z.1) = z.1
  right : ∀ h : I, ∀ᶠ w in 𝓝 (x,h), base w.1 = q (p w.1,w.2) → lift w.2 (inv w.1) = w.1

structure StripChart (p : C(X,ℂ)) (base : X → B) (q : ℂ × I → B) (x : X)
    extends LoopChart p base q x where
  time : ∀ h : I, ∀ᶠ z in 𝓝 ((0 : ℂ × ℂ),h), p (lift z.2 z.1) = z.1.2
  project : ∀ h : I, ∀ᶠ z in 𝓝 ((0 : ℂ × ℂ),h), base (lift z.2 z.1) = q (z.1.2,z.2)

structure BridgeChart (p : C(X,ℂ)) (base : X → B) (q : ℂ × I → B) (d : C(X,X)) (x : X)
    extends LoopChart p base q x where
  time : ∀ h : I, ∀ᶠ z in 𝓝 ((0 : ℂ × ℂ),h), p (lift z.2 z.1) = z.1.1*z.1.2
  project : ∀ h : I, ∀ᶠ z in 𝓝 ((0 : ℂ × ℂ),h), base (lift z.2 z.1) = q (z.1.1*z.1.2,z.2)
  deck : ∀ h : I, ∀ᶠ z in 𝓝 ((0 : ℂ × ℂ),h), lift z.2 z.1.swap = d (lift z.2 z.1)

end JSP1045.Prym.Near.Vary
