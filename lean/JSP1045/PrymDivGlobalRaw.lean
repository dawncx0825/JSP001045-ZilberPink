import JSP1045.PrymDivClass

/-! A global holomorphic form as a two-window representative, with
both primitives and the transition identically zero. -/
noncomputable section
set_option maxHeartbeats 140000
namespace JSP1045.Prym.Graph
open Function TopologicalSpace
open OAI.NumberTheory.Transcendence
variable {T : Type} [TopologicalSpace T] {R : RingSh (TopSite T)}
    {Q : PrelogSh R} (D : DiffSh Q) {m : D.omega.Raw}

def globalOne (h : ∀ x, D.omega.RegAt x m) : D.cdga.cx.globalCx.E 1 :=
  (D.piece 1).sheets.mkGlobal (fun x => D.gen x (m x))
    (D.gen.good.global (Sheets.global_iff_regAt.mpr h))

lemma globalOne_d (h : ∀ x, D.omega.RegAt x m)
    (low : ∀ x, Subsingleton ((D.stalk x).cdga.Piece 2)) :
    D.cdga.cx.globalCx.Cycle (globalOne D h) := by
  apply (Cx.cycle_iff (show (1:ℤ)+1=2 from rfl) _).2
  exact CxSh.section_ext fun x _ => (low x).elim .. 

def globalLocal (U : Opens T) (h : ∀ x, D.omega.RegAt x m) :
    LocalLift D U m (D.cdga.cx.intoRsections.f 1 (globalOne D h)) where
  regular := fun _ _ => h _
  p := 0
  eqn := by
    rw [map_zero,eq_comm,sub_eq_zero]
    rfl

def globalPatched (U V : Opens T) (h : ∀ x, D.omega.RegAt x m)
    (low : ∀ x, Subsingleton ((D.stalk x).cdga.Piece 2)) : Patched D U V m m 0 where
  z := D.cdga.cx.intoRsections.f 1 (globalOne D h)
  cycle := (globalOne_d D h low).map _
  l := globalLocal D U h
  r := globalLocal D V h
  reg := fun {x} _ => R.regAt_zero x
  sub := by
    have eq : zeroPart D (U := U ⊓ V) (f := 0) (fun {x} _ => R.regAt_zero x) = 0 := by
      apply CxSh.section_ext
      intro x _
      exact map_zero (D.base x)
    simp only [globalLocal,map_zero,sub_zero,eq]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.globalPatched

