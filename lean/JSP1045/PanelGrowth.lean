import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ScalarExactness
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ConstantRank
import OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodBase.Bases

/-! For an exact sequence of panels, bounds for the inverse period matrices
of the outer terms and the forward periods of the middle term suffice.
No splitting of the extension as a variation is needed. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Matrix
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {H : Hall} {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k]
    {X : Panel 2 H n} {Y : Panel 2 H m} {Z : Panel 2 H k}

def Upper (P : H.Mark → GL n ℂ) : Prop :=
  ∀ {S : Type} [SACoord S] [TopologicalSpace S] [SASpace Set.univ S]
    (x : S → H.Mark), Continuous x → SemialgebraicMark x →
    ∀ b : Growth S, b.marks x → b.Mat (fun t => (P (x t)).val)

theorem dual (h : Moderate X.P) : Moderate X.dual.P := by
  intro S _ _ _ x hx hs b hb
  have hp := h x hx hs b hb
  exact ⟨fun i j => hp.2 j i,fun i j => hp.1 j i⟩

structure Square (P : H.Mark → GL n ℂ) (Q : H.Mark → GL m ℂ) where
  β : Matrix m n ℚ
  dR : Matrix m n H.A
  comm (s) : (Q s).val * dR.map (H.eval s) = β.map (algebraMap ℚ ℂ) * (P s).val

section
variable {X : H.Mark → GL n ℂ} {Y : H.Mark → GL m ℂ} {Z : H.Mark → GL k ℂ}

private theorem Square.splits (f : Square X Y) :
    ∃ G : Matrix n m H.A, f.dR * G * f.dR = f.dR := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.of_prerequisites
  apply Polish.split (k := f.β.rank)
  intro s
  have i := (isUnit_iff_isUnit_det _).mp (X s).isUnit
  have j := (isUnit_iff_isUnit_det _).mp (Y s).isUnit
  rw [← rank_mul_eq_right_of_isUnit_det _ _ j, f.comm, rank_mul_eq_left_of_isUnit_det _ _ i,
    rank_map]

private theorem split_betti (f : Square X Y) :
    let A := f.β.map (algebraMap ℚ ℂ)
    ∃ F : Matrix n m ℂ, A * F * A = A := by
  obtain ⟨F,e⟩ := f.splits
  let s := H.zero
  let A := f.β.map (algebraMap ℚ ℂ)
  let U := X s
  let V := Y s
  let D := f.dR.map (H.eval s)
  have he : V.val * D = A * U.val := f.comm s
  have hd := pseudo_map e (H.eval s)
  change D * _ * D = D at hd
  refine ⟨U.val * F.map (H.eval s) * V⁻¹.val,?_⟩
  apply mat_cancel_right (msurj_gl U)
  change A * _ * A * U.val = A * U.val
  rw [Matrix.mul_assoc _ A,← he,← Matrix.mul_assoc A,← Matrix.mul_assoc A,← he,
    Matrix.mul_assoc _ V⁻¹.val,← Matrix.mul_assoc V⁻¹.val,show V⁻¹.val * V.val = 1 from V.inv_val,Matrix.one_mul,
    Matrix.mul_assoc,Matrix.mul_assoc V.val,← Matrix.mul_assoc D,hd]

private theorem inv_formula (f : Square X Y) (g : Square Y Z)
    (h : Function.Exact f.β.mulVec g.β.mulVec)
    {F : Matrix n m ℂ}
    (hF : f.β.map (algebraMap ℚ ℂ) * F * f.β.map (algebraMap ℚ ℂ) =
      f.β.map (algebraMap ℚ ℂ))
    {G : Matrix m k H.A} (hG : g.dR * G * g.dR = g.dR) (s : H.Mark) :
    let B := f.dR.map (H.eval s) * (X s)⁻¹.val * F
    let C := G.map (H.eval s) * (Z s)⁻¹.val * g.β.map (algebraMap ℚ ℂ)
    B + (C - B * (Y s).val * C) = (Y s)⁻¹.val := by
  let A := f.β.map (algebraMap ℚ ℂ)
  let D := g.β.map (algebraMap ℚ ℂ)
  let U := X s
  let V := Y s
  let W := Z s
  let B := f.dR.map (H.eval s) * U⁻¹.val * F
  let C := G.map (H.eval s) * W⁻¹.val * D
  have a : V.val * B = A * F := by
    unfold B
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,f.comm,Matrix.mul_assoc _ U.val,
      show U.val * U⁻¹.val = 1 from U.val_inv,Matrix.mul_one]
  have b : D * (1 - V.val * C) = 0 := by
    apply mat_cancel_right (msurj_gl V)
    have e : W.val * g.dR.map (H.eval s) = D * V.val := g.comm s
    have c : C * V.val = G.map (H.eval s) * g.dR.map (H.eval s) := by
      unfold C
      rw [Matrix.mul_assoc,← e,Matrix.mul_assoc,← Matrix.mul_assoc W⁻¹.val,
        show W⁻¹.val * W.val = 1 from W.inv_val,Matrix.one_mul]
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.zero_mul,← Matrix.mul_assoc D,
      Matrix.mul_assoc _ C,← e,c,Matrix.mul_assoc,← Matrix.mul_assoc (g.dR.map _),
      pseudo_map hG,sub_self]
  have t : Function.Exact A.mulVec D.mulVec := (mat_exact_scalar (algebraMap ℚ ℂ) _ _).mpr h
  have r : (1 - A * F) * (1 - V.val * C) = 0 := by
    rw [← mat_range_le_ker,← range_pseudo hF,← mat_exact_iff.mp t,mat_range_le_ker]
    exact b
  change B + (C - B * V.val * C) = V⁻¹.val
  apply mat_cancel_left (minj_gl V)
  rw [Matrix.mul_add,Matrix.mul_sub,a,← Matrix.mul_assoc V.val _ C,← Matrix.mul_assoc V.val B,
    a,show V.val * V⁻¹.val = 1 from V.val_inv,Matrix.mul_assoc (A * F)]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at r
  rw [sub_eq_iff_eq_add.mp r]
  abel

theorem bounded (f : Square X Y) (g : Square Y Z)
    (h : Function.Exact f.β.mulVec g.β.mulVec)
    (hx : Upper (fun s => glDual (X s))) (hz : Upper (fun s => glDual (Z s))) (hy : Upper Y) :
    Moderate Y := by
  obtain ⟨F,hF⟩ := split_betti f
  obtain ⟨G,hG⟩ := g.splits
  intro S _ _ _ x c a b hb
  have xx : b.Mat (fun t => (X (x t))⁻¹.val) := fun i j => hx x c a b hb j i
  have zz : b.Mat (fun t => (Z (x t))⁻¹.val) := fun i j => hz x c a b hb j i
  have yy := hy x c a b hb
  have hB := ((hb.mat f.dR).mul xx).mul (Growth.mat_const F)
  have hC := ((hb.mat G).mul zz).mul (Growth.mat_const (g.β.map (algebraMap ℚ ℂ)))
  have hBC := (hB.mul yy).mul hC
  refine ⟨yy,?_⟩
  intro i j
  refine ((hB i j).add ((hC i j).add ((Growth.const (-1:ℂ)).mul (hBC i j)))).congr ?_
  intro t
  simp only [neg_one_mul,← sub_eq_add_neg]
  exact congrArg (fun M : Matrix m m ℂ => M i j) (inv_formula f g h hF hG (x t))

end

theorem extension (f : X.Map Y) (g : Y.Map Z)
    (h : Function.Exact f.β.mulVec g.β.mulVec)
    (hx : Upper X.dual.P) (hz : Upper Z.dual.P) (hy : Upper Y.P) :
    Moderate Y.P :=
  bounded (X := X.P) (Z := Z.P) ⟨f.β,f.dR,f.comm⟩ ⟨g.β,g.dR,g.comm⟩ h hx hz hy

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.bounded
#print axioms JSP1045.PanelGrowth.extension
