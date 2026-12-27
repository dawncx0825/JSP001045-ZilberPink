import JSP1045.PrymDivMarkedFlag
import JSP1045.PrymRelayPre

/-! Pointwise criterion for the pre-clock comparison. Kernel classes
are tested only over the rational numbers, and the chosen columns
may include all representatives of the relative first Hodge step. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Graph
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection Disk
local notation "η" => algebraMap ℚ ℂ

variable [Current] {n l k d : Type} [Fintype n] [DecidableEq n] [Fintype d]
    [Fintype l] [DecidableEq l] [Fintype k] [DecidableEq k]
    {S T : Hall} {b : CurveInduction S} {o : Hom T b.Y.H} {s : T.Mark}
    {z : o.ψ b.t = 0} {V : Coeff (H b) n} {R : Model b V}
    {a : Bank.Arc b o z (T.loc s)} {M : Panel 2 T l}
    {P : Matrix n n ℚ} {i : Matrix n k ℚ} {j : Matrix l k ℚ}

theorem PrePoint.sketch (g : PrePoint V a M P i j) (good : V.Good)
    (wt : V.w = 1) (grade : ∀ u, 0 ≤ V.grade u ∧ V.grade u ≤ 1)
    (nz : o.pt (T.loc s) R.L.a ≠ 0)
    (w₀ : ∀ t, j.map η *ᵥ t ∈ (M.fiber s).W 0 → i.map η *ᵥ t ∈ (P.map η).mulVecLin.range)
    (w₁ : ∀ t, j.map η *ᵥ t ∈ (M.fiber s).W 1 → P.map η *ᵥ (i.map η *ᵥ t) = 0)
    (D : Matrix n d T.A) (E : Matrix l d T.A) (I : Set d)
    (onto : Surjective (E.map (T.eval s)).mulVec)
    (flags : (M.fiber s).F 1 ≤ Submodule.span ℂ (((M.P s).val * E.map (T.eval s)).col '' I))
    (support : ∀ u ∈ I, (D.map (T.eval s)).col u ∈ standardFiltration V.grade 1)
    (measure : ∀ {N : Matrix n n ℂ} {C : GL n ℂ}, IsNilpotent N →
      ∀ lim : FaceLimit b (o.pt (T.loc s)) R.localCoeff.P N C,
        let U := (lim.marked a.approach).val
        let X := U * D.map (T.eval s)
        let Y := (M.P s).val * E.map (T.eval s)
        (∀ u, ∃ t, i.map η *ᵥ t = X.col u ∧ j.map η *ᵥ t = Y.col u) ∧
        ∀ t, j *ᵥ t = 0 → η ∘ (i *ᵥ t) ∈ X.mulVecLin.range) :
    Sketch R a M D E i j := by
  obtain ⟨N,C,nil,lim,flag⟩ := marked_flag R a good wt grade nz P g.square g.inertia i j g.mono
    _ g.lo g.hi w₀ w₁
  obtain ⟨col,zero⟩ := measure nil lim
  refine ⟨N,C,nil,lim,flag (column_flags i j _ _ col _ _ I ?_ flags),
    column_test i j _ _ g.mono col ?_ zero⟩
  · intro u hu
    exact ⟨_,support u hu,rfl⟩
  intro y
  obtain ⟨x,rfl⟩ := msurj_gl (M.P s) y
  obtain ⟨v,rfl⟩ := onto x
  exact ⟨v,(mulVec_mulVec ..).symm⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.PrePoint.sketch
