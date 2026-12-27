import JSP1045.PrymUniformSeat

/-! A single algebraic time displacement in the chosen coordinates.
Both the lift and the domain on which it works are semialgebraic. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Disk
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport GrowthData AG
open Filter _root_.Topology Set
variable {S : Hall} (b : CurveInduction S) [Fintype b.ι]

def vertical (z : ℂ) : Option b.ι → ℂ := splice 0 z
def shift (p : b.Y.Pt × ℂ) := (p.1,plane b p.1 + vertical b p.2)
def axis (x : b.Y.Pt) (z : ℂ) := locate b x (plane b x + vertical b z)
def domain (x : b.Y.Pt) (z : ℂ) := works b x (plane b x + vertical b z)

lemma shift_sa {K : Set ℝ} : SA K (shift b) := by
  have c : SA K (vertical b) := by
    apply SA.pi
    intro i
    cases i
    · exact SA.self
    change SA K (fun _ : ℂ => (0 : ℂ))
    sadef
  exact SA.self.fst.prod_mk (((plane_sa b).comp SA.self.fst).add (c.comp SA.self.snd))

lemma axis_sa {K : Set ℝ} : SA K (Function.uncurry (axis b)) :=
  (locate_sa b).comp (shift_sa b)

lemma domain_sa {K : Set ℝ} : SA K (Function.uncurry (domain b)) :=
  (works_sa b).comp (shift_sa b)

lemma vert_zero : vertical b 0 = 0 := by funext i; cases i <;> rfl

lemma axis_zero (x : b.Y.Pt) : axis b x 0 = x := by
  rw [axis,vert_zero,add_zero,locate_center]

lemma shift_cont : Continuous (shift b) := by
  have c : Continuous (vertical b) := by
    apply continuous_pi
    intro i
    cases i
    · exact continuous_id
    exact continuous_const
  exact continuous_fst.prodMk (((plane_cont b).comp continuous_fst).add (c.comp continuous_snd))

lemma domain_near (x : b.Y.Pt) :
    ∀ᶠ p : b.Y.Pt × ℂ in 𝓝 (x,0), domain b p.1 p.2 := by
  have l := (shift_cont b).tendsto (x,0)
  rw [show shift b (x,0) = (x,plane b x) by simp [shift,vert_zero]] at l
  exact l.eventually (works_near b x)

lemma axis_cont {x : b.Y.Pt} {z : ℂ} (h : domain b x z) :
    ContinuousAt (Function.uncurry (axis b)) (x,z) :=
  (locate_hol b h).continuousAt.comp (x := (x,z)) (g := Function.uncurry (locate b)) (f := shift b) (shift_cont b).continuousAt

lemma axis_time {x : b.Y.Pt} {z : ℂ} (h : domain b x z) (t : x b.t = 0) :
    axis b x z b.t = z := by
  have e : axis b x z b.t = x b.t + z := congrFun h.1 none
  rw [e,t,zero_add]

lemma axis_base {x : b.Y.Pt} {z : ℂ} (h : domain b x z) :
    other b (axis b x z) = other b x := by
  funext i
  have e : axis b x z (b.ξ i) = x (b.ξ i) + 0 := congrFun h.1 (some i)
  exact e.trans (add_zero _)

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.axis_cont
#print axioms JSP1045.Prym.Disk.domain_sa
