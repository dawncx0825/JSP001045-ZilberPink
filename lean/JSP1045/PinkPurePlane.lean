import JSP1045.PinkPureDisk
import JSP1045.PinkPureSupply

/-! Common data for the open half-planes, including their translations
and the frames for all powers. The translation parameters outside b have
no effect. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower Disk

structure CuspPlane {m : PointedDomain} {l : m.PureDomainData}
    (L : FlagLine l.directStage) (K : m.Level) where
  κ : Type
  α : Type
  [fk : Fintype κ]
  [dk : DecidableEq κ]
  [fa : Fintype α]
  b : Finset κ
  ε : ℝ
  pos : 0 < ε
  R : (α → ℂ) →L[ℂ] (κ → ℂ)
  ro : ∀ w, ∀ i ∈ b, R w i = 0
  p : (κ → ℂ) → m.dom
  cont : ContinuousOn p (zone b ε)
  iso : ∀ z ∈ core b, HolIsoAt (fun w => p (z + R w)) 0
  d : (κ → ℝ) → m.moves
  rational : ∀ a : κ → ℚ, d (fun i => a i) ∈ m.rats
  enlarge : ∀ A : ℝ, ∃ (δ : m.moves) (r : ℝ), δ ∈ m.rats ∧ A < r ∧
    ∀ a, δ * d a * δ⁻¹ = d (r • a)
  step : ∀ i ∈ b, d (Pi.single i 1) ∈ m.deck K ∧ d (Pi.single i 1) ≠ 1
  period : ∀ J : m.Level, ∃ D : ℕ, 0 < D ∧
    ∀ a : κ → ℤ, d ((D:ℝ) • (fun i => (a i : ℝ))) ∈ m.deck J
  move : ∀ z ∈ zone b ε, ∀ a, p (z + Disk.shift b a) = d a • p z
  v : ∀ n, (κ → ℂ) → (high L n).m → ℂ
  nz : ∀ n, ∀ z ∈ zone b ε, v n z ≠ 0
  action : ∀ n, ∀ z ∈ zone b ε, ∀ a, v n (z + Disk.shift b a) = travel (high L n) (d a) (v n z)
  scalar : ∀ n, ∀ u : (high L n).formSpace ⊥, ∃ f : (κ → ℂ) → ℂ,
    (∀ z ∈ zone b ε, AnalyticAt ℂ f z ∧ f z • v n z = u.val (p z)) ∧
    Soft (principal (zone b ε)) (fun z => 2 + ‖z‖) f
attribute [instance] CuspPlane.fk CuspPlane.dk CuspPlane.fa

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.CuspPlane
