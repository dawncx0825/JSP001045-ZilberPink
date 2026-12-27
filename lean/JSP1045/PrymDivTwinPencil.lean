import JSP1045.PrymDivTwinLin
import JSP1045.PrymDivTwinPull
import OAI.NumberTheory.Transcendence.Geo.QC.Scalar

/-! Assemble the correction with varying second direction.
The time function and every component of the direction come from
the parameter scheme. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence LogSch LogFam
variable {K : Type} [CommRing K] {X : SchFT K} {L : X.X.Line} {U V : Opens X.X}
    {s f h : X.X.Raw} {ι : Type} [Fintype ι] {w : ι → X.X.Raw}

lemma dx_coeff (X : SchFT K) (t : K) (x : X.X) :
    ((od X).stalk x).dx (X.π.spCoord t x) = 0 :=
  Diff.rel_dx (((LogFam.ofSFT (Sp K)).obj X).π.log.stalk x)
    (Sp.raw t (X.π x))

def Twin.scalar (t : K) {a : X.X.Raw} (D : Twin X L U V s f a) :
    Twin X L U V s f (X.π.spCoord t * a) :=
  D.scale (fun x => (X.π.regAt_spCoord t x).to𝒪) (dx_coeff X t)

theorem Twin.pencil (t : K) (c : ι → K) (D : Twin X L U V s f 1)
    (A : Twin X L U V s f (ratio s h))
    (B : ∀ i, Twin X L U V s f (ratio s (w i))) :
    ∃ E : Twin X L U V s f
        (1 - X.π.spCoord t * ratio s h - (X.π.spCoord t)^2 *
          ratio s (∑ i, X.π.spCoord (c i) * w i)),
      E.l = D.l - X.π.spCoord t • A.l - (X.π.spCoord t)^2 •
        (∑ i, X.π.spCoord (c i) • (B i).l) ∧
      E.r = D.r - X.π.spCoord t • A.r - (X.π.spCoord t)^2 •
        (∑ i, X.π.spCoord (c i) • (B i).r) := by
  obtain ⟨F,fl,fr⟩ := Twin.sum (fun i => (B i).scalar (c i))
  have eq : (∑ i, X.π.spCoord (c i) * ratio s (w i)) =
      ratio s (∑ i, X.π.spCoord (c i) * w i) := by
    unfold ratio
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  let G := F.change (b := ratio s (∑ i, X.π.spCoord (c i) * w i)) (fun x _ => congrFun eq x)
  have et : X.π.spCoord (t^2) = (X.π.spCoord t)^2 := map_pow X.π.spCoord _ _
  let E := (D.subPair (A.scalar t)).subPair (G.scalar (t^2))
  have e : (1 - X.π.spCoord t * ratio s h - X.π.spCoord (t^2) *
      ratio s (∑ i, X.π.spCoord (c i) * w i)) =
      1 - X.π.spCoord t * ratio s h - (X.π.spCoord t)^2 *
        ratio s (∑ i, X.π.spCoord (c i) * w i) := by rw [et]
  refine ⟨E.change (fun x _ => congrFun e x),?_,?_⟩
  · change D.l - X.π.spCoord t • A.l - X.π.spCoord (t^2) • F.l = _
    rw [fl,et]
    rfl
  · change D.r - X.π.spCoord t • A.r - X.π.spCoord (t^2) • F.r = _
    rw [fr,et]
    rfl

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Twin.pencil
