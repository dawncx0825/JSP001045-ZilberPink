import JSP1045.PrymArcCut

/-! Shortening a marked ray changes neither its arithmetic identification
nor the rational limit marking. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Bank.Arc
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart Filter _root_.Topology Set
open scoped unitInterval
variable {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {z : o.ψ b.t = 0} {x y w : D.Pt} (v : Arc b o z x) {n : Type} [DecidableEq n] [Fintype n]

lemma mark_cut {P : (H b).Mark → GL n ℂ} {N : Matrix n n ℂ} {C : GL n ℂ}
    (h : FaceLimit b (o.pt x) P N C) (nil : IsNilpotent N) (u : I) (hu : 0 < u) :
    h.mark (v.cut u hu).approach = h.mark v.approach :=
  h.unique _ nil _ ((h.limit v.approach).comp (short_r u hu))

variable [Current]

lemma up_trans (a : Arc b o z y) (d : Arc b o z w) (p : D.Route x y) (q : D.Route y w) :
    v.up d (p.trans q) = (v.up a p).trans (a.up d q) := by
  unfold up
  erw [(extended b o z).up_trans v.runs a.runs d.runs p q]
  exact send_trans _ v.endpt a.endpt d.endpt _ _

theorem tr_cut (V : ArithmeticSystem 2 (H b) n) (u : I) (hu : 0 < u) :
    V.tr _ _ ((v.cut u hu).up v (.refl _)) = 1 := by
  let d := Set.Icc.convexComb u 1
  have dc : Continuous d := Set.Icc.continuous_convexComb _ _
  have dh (i : I) : 0 < d i := lt_of_lt_of_le hu (Set.Icc.le_convexComb unitInterval.le_one' i)
  let p : Path ((v.cut u hu).lift 1) (v.lift 1) := {
    toFun := v.lift ∘ d
    continuous_toFun := v.approach.cont.comp_continuous dc dh
    source' := by simp [d,cut]
    target' := by simp [d]
  }
  refine sail_square (project b) V (v.cut u hu).runs v.runs _ _ p
    (fun i => v.short (d i)) ?_ ?_ ?_ ?_
  · simp [d,cut]
  · have eq : v.short 1 = v.ray := by ext <;> simp [short]
    simp [d,eq]; rfl
  · have ct : Continuous (fun t : I × I => d t.1 * t.2) :=
      (dc.comp continuous_fst).mul continuous_snd
    exact ⟨v.runs.cont.comp ct,v.runs.arg.comp ct.continuousOn (fun _ k => k)⟩
  exact fun i => ⟨_,v.short_runs _ (dh i),v.tip_project _ (dh i)⟩

end JSP1045.Prym.Bank.Arc
#print axioms JSP1045.Prym.Bank.Arc.tr_cut
#print axioms JSP1045.Prym.Bank.Arc.mark_cut
