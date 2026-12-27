import JSP1045.PrymNodeSlowChart
import JSP1045.PrymNeckRadial

/-! The central chord computation is common to ordinary and radial
arcs. A vanishing circle contributes zero for a regular central form. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Metric Set
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
open Neck Near.Vary
open scoped unitInterval
attribute [local irreducible] Neck.lineValue
local notation "D" => ℂ × ℂ
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {S : Scheme.{0}} {Y : SFT S} {b : ℝ → S.pt ℂ} {X : Type}
    {g : D → Y.X.pt ℂ} {m : (omega Y).Raw} {R r : ℝ}
    {c : ∀ ε, (cochain ℂ (Y.π.An (b ε))).E 1}
    {j : ∀ ε, Y.π.An (b ε) → X} {F : D → X} {f : Strip X}
    {y s k a d u α : D → ℂ} {ι : Type} [Fintype ι] {B C : ι → D → ℂ}
local notation "A" => Neck.coeff (numerator k a d B C) u
local notation "ax" => fun x : ℝ => ((x:ℂ),(0:ℂ))
local notation "Z" => fun ε => Y.π.An (b ε)

def ReadsChord (P : Strip X → Prop) (𝒴 : ℝ → Type) [∀ ε, TopologicalSpace (𝒴 ε)]
    (j : ∀ ε, 𝒴 ε → X) (c : ∀ ε, (cochain ℂ (𝒴 ε)).E 1)
    (F : D → X) (y s w : D → ℂ) (R : ℝ) : Prop :=
  ∀ l m : ℂ, ‖l‖ < R → ‖m‖ < R → ∀ f : Strip X,
    (∀ i : I, f (0,1) i = F (chord l m 0 i)) →
    (∃ ζ : ℂ, (ζ = 1 ∨ ζ = -1) ∧
      (∀ x ∈ Icc (0:ℝ) 1, y (chord l m 0 x) * ζ = s (chord l m 0 x)) ∧
      HasLimit 𝒴 j c f (ζ * lineValue w l m 0)) → P f

variable {P : Strip X → Prop} {v : D → ℂ}

theorem LineWindow.test (o : LineWindow Y b j c F R (Neck.coeff v u))
    (central : CentralDisk y s a α R)
    (nz : ∀ z ∈ ball (0:D) R, y z ≠ 0)
    (form : ∀ z : D, z.2 = 0 → v z = a z / y z)
    (read : ReadsChord P Z j c F y s (Neck.coeff α u) R) : LineTest P F R := by
  intro l w f hl hw el ew e
  refine read _ _ el ew f (fun i => ?_) (o.signed hl hw el ew e central nz form)
  rw [e,regular_zero]

theorem NeckWindow.test (o : NeckWindow Y b j c F R A)
    (central : CentralDisk y s a α R) (nk : k 0 ≠ 0)
    (root : ∀ z ∈ ball (0:D) R, z.1 - z.2 = k z * y z)
    (read : ReadsChord P Z j c F y s (Neck.coeff α u) R)
    (trivial : ∀ f : Strip X, (∀ i, f (0,1) i = F 0) → HasLimit Z j c f 0 → P f) :
    NeckTest P F R := by
  constructor
  · intro r f hr sr e
    obtain ⟨ζ,hζ,sg,lim⟩ := o.signed central nk root hr sr e
    have hz : ‖(0:ℂ)‖ < R := by rw [norm_zero];exact hr.trans sr
    have hm : ‖(r:ℂ)‖ < R := by simpa [abs_of_pos hr] using sr
    refine read 0 r hz hm f (fun i => ?_) ⟨ζ,hζ,
      reparam_axis (P := fun z => y z * ζ = s z) hr.le sg,lim⟩
    rw [e,radial_central]
  · intro f hr e
    have v := o.turn hr e
    rw [zero_residue _ _ _ _ _ _ (center_vanish central hr nk root),zero_mul,smul_zero] at v
    refine trivial f (fun i => ?_) v
    rw [e]
    apply congrArg
    ext <;> simp [mid]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.LineWindow.test
#print axioms JSP1045.Prym.Graph.NeckWindow.test
