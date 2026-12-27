import JSP1045.PrymFanCanonical

/-! Read a limit marking in a fixed lift of the local disk. Only the
equivariance of the period is needed here. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Bank
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
variable {S J : Hall} {b : CurveInduction S} {y : b.Y.Pt}
    {n : Type} [DecidableEq n] [Fintype n]
    {N : Matrix n n ℂ} {C : GL n ℂ} (V : Coeff (H b) n)
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)

include eq in
lemma FaceLimit.transition (h : FaceLimit b y V.P N C) (nil : IsNilpotent N)
    {p q : I → (H b).Mark} {z u : I → ℂ} (k : Approach b p z y) (j : Approach b q u y)
    (time : u = z) (e : ∀ i, 0 < i → (H b).loc (p i) = (H b).loc (q i)) :
    h.mark k = h.mark j * V.shift _ _ (e 1 zero_lt_one) := by
  subst u
  let U := Ioi (0:I)
  have : LocallyPathConnectedSpace I := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
    (isOpen_Ioi.isConnected_iff_isPathConnected.mp ⟨⟨(1:I),show (0:I) < 1 from zero_lt_one⟩,isPreconnected_Ioi⟩)
  let f : C(U,(H b).Mark) := ⟨_,k.cont.domRestrict⟩
  let g : C(U,(H b).Mark) := ⟨_,j.cont.domRestrict⟩
  have r (x : U) : (H b).loc (f x) = (H b).loc (g x) := e x x.prop
  apply h.change k nil j
  filter_upwards [eventually_mem_nhdsWithin] with i hi
  have w : V.shift _ _ (e i hi) = V.shift _ _ (e 1 zero_lt_one) :=
    V.shift_eq f g r ⟨i,hi⟩ ⟨(1:I),show (0:I) < 1 from zero_lt_one⟩
  rw [eq _ _ (e i hi),w]

namespace Fan.Line
variable [Fintype b.ι] {o : Hom J b.Y.H} {z : o.ψ b.t = 0} {x : J.Pt} {c : b.Y.A}
    {D : Coordinates b (o.pt x) c} (L : Fan.Line D)
    {a : D.W → ℂ → (H b).Mark} (v : Arc b o z x)

include eq in
theorem mark_shift (h : FaceLimit b (o.pt x) V.P N C) (nil : IsNilpotent N)
    (ha : D.Lifts a) (hy : o.pt x b.t = 0) (f : L.ray = v.ray)
    (e : ∀ i, 0 < i → L.seat i = wet b (v.lift i)) :
    h.mark v.approach = h.mark (L.canonical ha hy) *
      V.shift _ _ (L.tip_eq v ha e 1 zero_lt_one) :=
  h.transition V eq nil v.approach (L.canonical ha hy) (congrArg Ray.z f) (L.tip_eq v ha e)

end Fan.Line
end JSP1045.Prym
#print axioms JSP1045.Prym.Fan.Line.mark_shift
