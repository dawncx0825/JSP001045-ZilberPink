import JSP1045.PrymGraphPoint

/-! Rational and arithmetic information at one marked ray,
separated from the comparison of limiting periods. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection Cusp IteratedPeriods
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S T : Hall} {b : CurveInduction S} {o : Hom T b.Y.H}
    {z : o.ψ b.t = 0} {n l k d : Type} [DecidableEq n] [Fintype n]
    [Fintype l] [DecidableEq l] [Fintype k] [Fintype d]
    (V : Coeff (H b) n) (R : Model b V)
    {s : T.Mark} (a : Bank.Arc b o z (T.loc s))
    (M : Panel 2 T l) (D : Matrix n d T.A) (E : Matrix l d T.A)
    (P : Matrix n n ℚ) (i : Matrix n k ℚ) (j : Matrix l k ℚ)

structure PrePoint : Prop where
  square : P * P = 0
  inertia : (V.tr _ _ a.inertia).val = 1 + P.map ρ
  mono : Injective i.mulVec
  large : P.mulVecLin.ker ≤ i.mulVecLin.range
  shear : ∀ x, ∃ y, i *ᵥ y = P *ᵥ (i *ᵥ x) ∧ j *ᵥ y = 0
  lo : (M.fiber s).F 0 = ⊤
  hi : (M.fiber s).F 2 = ⊥
  w₀ : ∀ x, i *ᵥ x ∈ P.mulVecLin.range → η ∘ (j *ᵥ x) ∈ (M.fiber s).W 0
  w₁ : ∀ x, P *ᵥ (i *ᵥ x) = 0 → η ∘ (j *ᵥ x) ∈ (M.fiber s).W 1

structure Certified (G : (n → ℚ) → (l → ℚ) → Prop) : Prop where
  point : PrePoint V a M P i j
  onto : Surjective j.mulVec
  columns : ∀ v w, G v w ↔ ∃ x, i *ᵥ x = v ∧ j *ᵥ x = w
  zero : ∀ x, j.map η *ᵥ x ∈ (M.fiber s).W 0 → i.map η *ᵥ x ∈ (P.map η).mulVecLin.range
  one : ∀ x, j.map η *ᵥ x ∈ (M.fiber s).W 1 → P.map η *ᵥ (i.map η *ᵥ x) = 0

variable {V}

def Sketch : Prop :=
  ∃ (N : Matrix n n ℂ) (C : GL n ℂ), IsNilpotent N ∧
    ∃ lim : FaceLimit b (o.pt (T.loc s)) R.localCoeff.P N C,
    let U := (lim.marked a.approach).val
    (∀ x, i.map η *ᵥ x ∈ (standardFiltration V.grade 1).map U.mulVecLin →
      j.map η *ᵥ x ∈ (M.fiber s).F 1) ∧
    (fromRows (U * D.map (T.eval s)) ((M.P s).val * E.map (T.eval s))).mulVecLin.range =
      ((fromRows i j).map η).mulVecLin.range


variable {R a M D E P i j}

theorem PrePoint.finish (h : PrePoint V a M P i j)
    (k : Sketch R a M D E i j) : AtPoint R a M D E P i j :=
  ⟨h.square,h.inertia,h.mono,h.large,h.shear,h.lo,h.hi,h.w₀,h.w₁,k⟩

theorem prePoint_of_graph {G : (n → ℚ) → (l → ℚ) → Prop}
    (sq : P * P = 0) (inertia : (V.tr _ _ a.inertia).val = 1 + P.map ρ)
    (cols : ∃ (d : ℕ) (i : Matrix n (Fin d) ℚ) (j : Matrix l (Fin d) ℚ),
      Injective i.mulVec ∧ Surjective j.mulVec ∧ P.mulVecLin.ker ≤ i.mulVecLin.range ∧
      ∀ v w, G v w ↔ ∃ x, i *ᵥ x = v ∧ j *ᵥ x = w)
    (shear : ∀ v w, G v w → G (P *ᵥ v) 0)
    (lo : (M.fiber s).F 0 = ⊤) (hi : (M.fiber s).F 2 = ⊥)
    (weights : ∀ v w, G v w →
      (v ∈ P.mulVecLin.range → η ∘ w ∈ (M.fiber s).W 0) ∧
      (P *ᵥ v = 0 → η ∘ w ∈ (M.fiber s).W 1)) :
    ∃ (d : ℕ) (i : Matrix n (Fin d) ℚ) (j : Matrix l (Fin d) ℚ),
      PrePoint V a M P i j ∧ Surjective j.mulVec ∧
      ∀ v w, G v w ↔ ∃ x, i *ᵥ x = v ∧ j *ᵥ x = w := by
  obtain ⟨d,i,j,mono,sur,large,col⟩ := cols
  have here (x) : G (i *ᵥ x) (j *ᵥ x) := (col _ _).mpr ⟨x,rfl,rfl⟩
  exact ⟨d,i,j,⟨sq,inertia,mono,large,
    fun x => (col _ _).mp (shear _ _ (here x)),lo,hi,
    fun x => (weights _ _ (here x)).1,fun x => (weights _ _ (here x)).2⟩,sur,col⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.PrePoint.finish
#print axioms JSP1045.Prym.Graph.prePoint_of_graph
