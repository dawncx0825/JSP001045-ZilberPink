import JSP1045.PrymFilShrink
import JSP1045.PrymFilActor
import JSP1045.PrymGraphDiagram

/-! Feed the arithmetic graph and the rational limiting column
directly into the finite refinement required by the diagram. -/
noncomputable section
set_option maxHeartbeats 470000
namespace JSP1045.Prym.TwoStep
open Filter Topology HallTile Graph Near Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection Cusp
open scoped Kronecker
local notation "K" => ℚ_[2]
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ K
variable [Current] {S D U : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {g : Pass D S} {W : Coeff (H b) Ix}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} (R : Model b V)
    {A : D.Mark → Matrix m (n × Ix) ℂ}
    (G : Bank.Rows (b := b) o (R.pair W) A)
    (r : b.x.comp o = g.toHom) (Z : ClockRows b o G.zero W)
    {s : D.Mark}
    (v : MarkedRay (H b) (Bank.basicEdge b o G.zero) (D.loc s).toRingHom)


variable (F : G.Frame) (gv : V.Good)
    (short : ∀ t, (F.fiber t).F 0 = ⊤ ∧ (F.fiber t).F 2 = ⊥)
    {l k : Type} [Fintype l] [DecidableEq l] [Fintype k]
    (a : MarkedRay (H b) (Bank.basicEdge b o G.zero) (D.loc D.zero).toRingHom)
    (M : ArithmeticSystem 2 D l)

include Z gv short in
theorem unit_on_graph
    {i : Matrix n k ℚ} {j : Matrix l k ℚ} {B : (n → ℚ) → (l → ℚ) → Prop}
    (e : ∀ v w, B v w ↔ ∃ t, i *ᵥ t = v ∧ j *ᵥ t = w)
    (inj : Injective i.mulVec)
    {P : Matrix n n ℚ} (pr : ProjectiveAt a V P)
    (d : n → D.A)
    (rat : ∀ t : D.Mark, Injective (D.eval t) → ∃ b' : MarkedRay (H b) (Bank.basicEdge b o G.zero)
        (D.loc t).toRingHom, ∃ N y, MarkValue R G r b' N y (D.eval t ∘ d))
    {x : n → ℚ} (h : MarkValue R G r a P x (D.eval D.zero ∘ d))
    (nz : x ≠ 0) (im : x ∈ P.mulVecLin.range)
    {w : l → ℚ} (hw : B x w) (nw : w ≠ 0)
    (fix : ∀ᶠ q in 𝓝 (1 : D.Anchor), (M.tr _ _ q).val *ᵥ (ρ ∘ w) = ρ ∘ w)
    (u : Pass U D) (pu : u.Pointed) (du : DenseFinite u)
    (act : Acts a V M (fun x y => (x,y) ∈ spanGraph B) u pu) :
    EventuallyUnit (F.panel.pull u) := by
  have n := remove_scalar a V M e inj pu act pr im hw nw fix
  have move (t : U.Mark) : U.eval t ∘ (u.ψ ∘ d) = D.eval (u.lift t) ∘ d := by
    change U.loc t ∘ (u.ψ ∘ d) = D.loc (u.lift t) ∘ d
    rw [u.loc_lift]
    rfl
  have aux (t : D.Mark) (pt : u.lift U.zero = t)
      (b' : MarkedRay (H b) (Bank.basicEdge b o G.zero) (D.loc t).toRingHom)
      (hb : MarkValue R G r b' P x (D.eval t ∘ d))
      (fixed : ∀ᶠ q in 𝓝 (1 : U.Anchor),
        (V.tr _ _ (b'.up b' (Ray.based u pt q))).val *ᵥ (ρ ∘ x) = ρ ∘ x) :
      EventuallyUnit (F.panel.pull u) := by
    subst t
    rw [← move] at hb
    have rg (t : U.Mark) (it : Injective (U.eval t)) :
        ∃ b' : MarkedRay (H b) (Bank.basicEdge b o G.zero) (D.loc (u.lift t)).toRingHom,
          ∃ N y, MarkValue R G r b' N y (U.eval t ∘ (u.ψ ∘ d)) := by
      rw [move]
      apply rat
      change Injective (D.loc (u.lift t))
      rw [u.loc_lift]
      exact it.comp (inj_of_dense du)
    obtain ⟨T,f,df,et,unit⟩ := unit_near R G r Z u (u.ψ ∘ d) F gv short rg b' hb nz im fixed
    rw [Panel.pull_comp] at unit
    exact ⟨T,f,df,et,unit⟩
  exact aux D.zero pu a h n

end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.unit_on_graph
