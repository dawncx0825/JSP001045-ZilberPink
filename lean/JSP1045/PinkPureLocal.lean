import JSP1045.PinkPureSeparate
import JSP1045.PinkPureRefine

/-! Local comparison only asks for finitely many rational translations.
All subsequent refinements admitting those translations inherit control. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower

def LocalControl {m : PointedDomain} {l : m.PureDomainData}
    (L : FlagLine l.directStage) (K : m.Level) (U : Set m.dom) :=
  ∃ S : Finset m.moves, (∀ g ∈ S, g.val ∈ m.P.pts ℚ) ∧
    ∀ J : m.Level, (∀ g ∈ S, ∀ k ∈ m.deck J, g*k*g⁻¹ ∈ m.deck K) →
      ∀ x : m.dom, Controlled L (m.deck J) x U

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}

def HasTubes (L : FlagLine s) (Γ : Subgroup s.G) :=
  ∃ (J : Type) (_ : Finite J) (T : J → Tube L Γ), TubeCover T

theorem TubeCover.tests {J : Type} [Finite J] {T : J → Tube L Γ} (c : TubeCover T)
    [CManifold s.D] (p : Peak L) (w : SummableAction Γ)
    (finite : ∀ n, FiniteDimensional ℂ ((high L n).formSpace Γ)) :
    ∀ᶠ n : ℕ in atTop, (∀ x y, (∀ g ∈ Γ, g • x ≠ y) → (high L n).Sep Γ x y) ∧
      ∃ F : FormSystem (high L n) Γ, ∀ x, ∃ i, (F.f i).val x ≠ 0 := by
  filter_upwards [c.separation p w,c.jets p w] with n sep j
  have : FiniteDimensional ℂ ((high L n).formSpace Γ) := finite n
  obtain ⟨F,h,-⟩ := FormSystem.choose_complete (L := high L n) (Γ := Γ) (fun _ => True)
  refine ⟨sep,F,fun x => ?_⟩
  obtain ⟨u,e,-⟩ := j x
  exact h.nz e

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.TubeCover.tests
