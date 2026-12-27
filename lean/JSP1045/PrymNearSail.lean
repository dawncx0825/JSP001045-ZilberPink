import JSP1045.PrymNearLocalized
import JSP1045.PrymNearNormal

/-! For a ribbon along a real Hall path, the horizontal lift at a
small positive time induces the path of the basic edge at that time. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Near
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology Metric
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open WholeCover Bank
open scoped unitInterval

variable {J D : Hall} {α : Type} [Finite α] {C : FreeBase (hallChart J) α}
    {o : Hom D C.Y.H} {z : o.ψ C.t = 0}
    {R : Ribbon C.forget.pt (Near.time C)}
    {x y : D.Pt} {s t : C.star.U.Pt} {p : Path x y}
    (h : Normal R (o.pt ∘ p)) {ε : ℝ}

def Normal.square (h : Normal R (o.pt ∘ p)) (ε : ℝ) (w : I × I) :=
  h.points (w.1,rayTime ε w.2)

lemma Normal.square_cont : Continuous (h.square ε) :=
  h.cont.comp (show Continuous (fun w : I × I => (w.1,rayTime ε w.2)) by unfold rayTime;fun_prop)

lemma Normal.square_time (pos : 0 < ε) (small : ε < R.δ) (i j : I) :
    h.square ε (i,j) C.t = rayTime ε j := h.time _ _ ((norm_rayTime pos j).trans_lt small)

lemma Normal.square_start (ε) (i) : h.square ε (i,0) = o.pt (p i) := by
  unfold Normal.square
  rw [show rayTime ε 0 = 0 by simp [rayTime],h.zero]
  rfl

abbrev baseEdge (C : FreeBase (hallChart J) α) (o : Hom D C.Y.H) (z : o.ψ C.t = 0) :=
  basicEdge C.toCurveInduction o z

def Follows (R : Ribbon C.forget.pt (Near.time C)) (ε : ℝ) (i : I)
    (r : Ray C.Y.A) := ∀ j, r.point j = (R.j (i,rayTime ε j)).toRingHom

include h in
theorem Normal.sail [Current] (pos : 0 < ε) (small : ε < R.δ)
    {a b : Ray (baseEdge C o z).A}
    (ha : (baseEdge C o z).Runs a x.toRingHom s.toRingHom)
    (hb : (baseEdge C o z).Runs b y.toRingHom t.toRingHom)
    (a0 : Follows R ε 0 a) (b1 : Follows R ε 1 b) (arg : a.z = b.z) :
    ∃ q : Path s t, (∀ i, (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (q i)) = R.j (i,ε)) ∧
      (baseEdge C o z).up ha hb (D.sail (.mk p)) = C.star.U.H.sail (.mk q) := by
  obtain ⟨q,eq,e⟩ := localized (b := C.toCurveInduction) (o := o) (z := z)
    p ha hb (h.square ε) h.square_cont (fun i => (a0 i).symm) (fun i => (b1 i).symm)
    (h.square_start ε) (fun i j =>
      (h.square_time pos small i j).trans (h.square_time pos small 0 j).symm) arg
  refine ⟨q,fun i => ?_,e⟩
  have u : C.star.loc.pt (q i) = h.points (i,ε) := by
    have a : rayTime ε 1 = ε := by simp [rayTime]
    exact (eq i).trans (congrArg (fun w => h.points (i,w)) a)
  exact (C.star.loc.seatOfEq u).trans (h.seat_eq (i,ε))

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Normal.sail
