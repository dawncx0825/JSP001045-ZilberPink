import JSP1045.PrymNearSweep
import JSP1045.PrymDivBasic

/-! For the basic edge the ordinary path of the open endpoints
is obtained by localization of the top side of a square. -/
noncomputable section
namespace JSP1045.Prym.Bank
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Lattice.Chart
open scoped unitInterval

variable {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H} {z : o.ψ b.t = 0}
    {x y : D.Pt} {u v : (H b).Pt} {a c : Ray (basicEdge b o z).A}

theorem localized [Current] (p : Path x y)
    (h : (basicEdge b o z).Runs a x.toRingHom u.toRingHom)
    (k : (basicEdge b o z).Runs c y.toRingHom v.toRingHom)
    (m : I × I → b.Y.Pt) (cm : Continuous m)
    (m0 : ∀ j, (m (0,j)).toRingHom = a.point j)
    (m1 : ∀ j, (m (1,j)).toRingHom = c.point j)
    (start : ∀ i, m (i,0) = o.pt (p i))
    (profile : ∀ i j, m (i,j) b.t = m (0,j) b.t) (arg : a.z = c.z) :
    ∃ q : Path u v, (∀ i, b.star.loc.pt (q i) = m (i,1)) ∧
      (basicEdge b o z).up h k (D.sail (.mk p)) = (H b).sail (.mk q) := by
  have l : m (0,1) = b.star.loc.pt u := Sol.ext (RingHom.congr_fun ((m0 1).trans h.finish))
  have r : m (1,1) = b.star.loc.pt v := Sol.ext (RingHom.congr_fun ((m1 1).trans k.finish))
  have nz : m (0,1) b.t ≠ 0 := by
    rw [l]
    exact (b.star.inlet.unit.map u.toRingHom).ne_zero
  have hit (i) : m (i,1) ∈ Set.range b.star.loc.pt := by
    rw [b.star.range_pt]
    exact (profile i 1).trans_ne nz
  choose w hw using hit
  have cw : Continuous w := b.star.openImm.isOpenEmbedding.isEmbedding.continuous_iff.mpr
    ((cm.comp (continuous_id.prodMk continuous_const)).congr fun i => (hw i).symm)
  let q : Path u v := ⟨⟨w,cw⟩,b.star.inj ((hw 0).trans l),b.star.inj ((hw 1).trans r)⟩
  refine ⟨q,hw,sweep p q h k (fun ij => (m ij).toRingHom)
    ((forget b.Y.H).continuous.comp cm) m0 m1 ?_ ?_ ?_ arg⟩
  · intro i
    rw [start]
    rfl
  · intro i
    exact congrArg Sol.toRingHom (hw i).symm
  intro i j
  exact (profile i j).trans (RingHom.congr_fun (m0 j) _)

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.localized
