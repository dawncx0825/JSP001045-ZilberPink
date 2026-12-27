import JSP1045.PrymModelRegular
import JSP1045.PrymProductGrowth

/-! Regularity of a marked period along the paths in the comparison test.
Compatibility with maps carrying the transverse parameter exactly to itself. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric
open Filter _root_.Topology Set Lattice.Chart Disk.Coordinates
open scoped unitInterval
variable {S T : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {c : CurveInduction T}

structure Approach (b : CurveInduction S) (p : I → (H b).Mark) (z : I → ℂ) (y : b.Y.Pt) : Prop where
  cont : ContinuousOn p (Ioi 0)
  log : ContinuousOn z (Ioi 0)
  lim : Tendsto (wet b ∘ p) (𝓝[>] 0) (𝓝 y)
  ratio : y b.t = 0 → Tendsto (fun i => Puiseux.q (z i) /
    (H b).eval (p i) (t b)) (𝓝[>] 0) (𝓝 1)

def Along (b : CurveInduction S) (W : Coeff (H b) n) :=
  ∀ ⦃p z y⦄, Approach b p z y → Regular (W.P ∘ p) z (𝓝[>] 0)

namespace Approach
variable {p : I → (H b).Mark} {z : I → ℂ} {y : b.Y.Pt} (h : Approach b p z y)
include h

theorem interior (W : Coeff (H b) n) (g : W.Good) (ne : y b.t ≠ 0) :
    Regular (W.P ∘ p) z (𝓝[>] 0) := by
  obtain ⟨v,rfl⟩ : y ∈ range b.star.loc.pt := by rw [b.star.range_pt];exact ne
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => nonempty_Ioc.mpr h)
  obtain ⟨x,_,u⟩ := mark_tendsto (a := p) (by
      intro s m
      obtain ⟨t,ht,u⟩ := basis.mem_iff.mp m
      exact ⟨_,basis.mem_of_mem ht,isPreconnected_Ioc,u⟩)
    (eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp h.cont))
    (b.star.openImm.isOpenEmbedding.tendsto_nhds_iff.mpr h.lim)
  have s : W.Sound := ⟨g.P_eq,g.pol,g.fits⟩
  refine ⟨0,IsNilpotent.zero,1,W.P x,((s.cont.tendsto _).comp u).congr ?_⟩
  intro i
  have eq : waveUnit (0 : Matrix n n ℂ) (-z i) = 1 := by
    apply Units.ext
    simp [waveUnit,wave]
  rw [eq,one_mul,one_mul]

theorem push (d : Hom b.Y.H c.Y.H) (a : Pass (H b) (H c))
    (e : c.star.loc.comp a.toHom = d.comp b.star.loc) (time : d.ψ c.t = b.t) :
    Approach c (a.lift ∘ p) z (d.pt y) := by
  have w (x : (H b).Mark) : wet c (a.lift x) = d.pt (wet b x) := by
    unfold wet
    rw [a.loc_lift]
    exact congrArg (fun f : Hom (H b) c.Y.H => f.pt ((H b).loc x)) e
  refine ⟨a.lift.continuous.comp_continuousOn h.cont,h.log,
    ((d.pt.continuous.tendsto _).comp h.lim).congr (fun i => (w (p i)).symm),?_⟩
  intro u
  change y (d.ψ c.t) = 0 at u
  rw [time] at u
  apply (h.ratio u).congr
  intro i
  have q := DFunLike.congr_fun (congrArg Sol.toRingHom (w (p i))) c.t
  change (H c).eval (a.lift (p i)) (t c) = (H b).eval (p i) (b.star.loc.ψ (d.ψ c.t)) at q
  rw [time] at q
  simp only [Function.comp_apply,q,t]

end Approach
end JSP1045.Prym
#print axioms JSP1045.Prym.Approach.push
