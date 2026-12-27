import JSP1045.PrymDivRawSplit
import JSP1045.PrymDivLogSplit
import JSP1045.PrymDivPoles
import JSP1045.PrymDivPatch

/-! The coefficient of every positive power of the smoothing parameter
has a global two-open correction by ordinary logarithmic forms. -/
noncomputable section
set_option maxHeartbeats 175000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Opposite Function TopologicalSpace
open OAI.NumberTheory.Transcendence LogSch LogFam Geo Cell
attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg
  CxSh.Arrow.onSection CxSh.intoRsections

variable {K : Type} [Field K] (P : SNC K)
    [HodgeComparison] [DivisorFacts] [IsAffine P.U.X]

theorem split_curve (σ : K →+* ℂ)
    (dim : ∀ x, P.U.π.rdim x < (2 : ℤ)) (bar : ∀ x, P.bar.π.rdim x = 1)
    {U V : Opens P.bar.X} (h : U ⊔ V = ⊤)
    (w : (logOmega P).Raw) (hw : (logOmega P).RegOn (U ⊓ V : Opens P.bar.X) w) :
    ∃ u v : (logOmega P).Raw,
      (logOmega P).RegOn U u ∧ (logOmega P).RegOn V v ∧
      ∀ x ∈ (U ⊓ V : Opens P.bar.X), u x - v x = w x := by
  have low (x : P.bar.X) : Subsingleton ((P.family.diff.stalk x).cdga.Piece 2) := by
    obtain ⟨b⟩ := (P.boundary.freeAt x).exists_basis
    apply Diff.piece_subsingleton _ b
    change (Nat.card (Fin (P.bar.π.rdim x)) : ℤ) < 2
    simp [bar]
  exact raw_split P.family.diff h (log_split σ P dim) low w hw

theorem solve (σ : K →+* ℂ)
    (dim : ∀ x, P.U.π.rdim x < (2 : ℤ)) (bar : ∀ x, P.bar.π.rdim x = 1)
    {U V : Opens P.bar.X} (h : U ⊔ V = ⊤)
    {f a : P.bar.X.Raw} (hf : P.bar.X.𝒪.RegOn (U ⊓ V : Opens P.bar.X) f)
    (ha : P.bar.X.𝒪.RegOn (U ⊓ V : Opens P.bar.X) a) :
    ∃ u v : (logOmega P).Raw, (logOmega P).RegOn U u ∧ (logOmega P).RegOn V v ∧
      ∀ x ∈ (U ⊓ V : Opens P.bar.X),
        u x - v x = correction (P.family.diff.stalk x) (f x) (a x) := by
  apply split_curve P σ dim bar h
    (fun x => correction (P.family.diff.stalk x) (f x) (a x))
  intro x hx
  have F := P.family.diff.map_dx.regAt (hf hx)
  have A := P.family.diff.map_dx.regAt (ha hx)
  exact ((ha hx).smul (F.add F)).add ((hf hx).smul A)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.solve
