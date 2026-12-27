import JSP1045.PrymFanSwitch
import JSP1045.PrymFanFamily

/-! An oscillating line in the family. Compactness of the direction
interval makes continuity at the cut independent of the selector. -/
noncomputable section
set_option maxHeartbeats 540000
namespace JSP1045.Prym.Fan
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Bank
open scoped unitInterval

variable (φ : I → I) (hc : ContinuousOn φ (Ioi 0))

include hc in
lemma diag_cont {E : Type} [TopologicalSpace E] {F : I × I → E}
    (h : Continuous F) (same : ∀ s, F (s,0) = F (φ 0,0)) :
    Continuous (fun i => F (φ i,i)) := by
  refine extend (h.comp_continuousOn (hc.prodMk continuousOn_id)) ?_
  apply tendsto_def.mpr
  intro v hv
  obtain ⟨u,hu,s,m⟩ := mem_nhds_iff.mp hv
  let bad := Prod.snd '' (F ⁻¹' u)ᶜ
  have c : IsClosed bad := isClosedMap_snd_of_compactSpace _ (s.preimage h).isClosed_compl
  have e : (0:I) ∈ badᶜ := by
    rintro ⟨⟨r,i⟩,n,hi⟩
    change i = 0 at hi
    subst i
    exact n (show F (r,0) ∈ u by rw [same];exact m)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (c.isOpen_compl.mem_nhds e)] with i hi
  exact hu (show F (φ i,i) ∈ u from by_contra fun d => hi ⟨(φ i,i),d,rfl⟩)

namespace Line
variable {S : Hall} {b : CurveInduction S} [Fintype b.ι] {y : b.Y.Pt} {c : b.Y.A}
    {D : Coordinates b y c} (L K : Fan.Line D)

def zigWith (F : I → Fan.Line D)
    (cw : Continuous (fun p : I × I => (F p.1).w p.2))
    (cu : ContinuousOn (fun p : I × I => (F p.1).u p.2) {p | 0 < p.2})
    (cv : Continuous (fun p : I × I => value (F p.1).u p.2))
    (cd : Continuous (fun p : I × I => (F p.1).d p.2)) : Fan.Line D where
  w := ⟨fun i => (F (φ i)).w i,diag_cont φ hc cw
    (fun s => (F s).start.trans (F (φ 0)).start.symm)⟩
  start := (F (φ 0)).start
  u i := (F (φ i)).u i
  cu := by
    let g : I → I × I := fun i => (φ i,i)
    have c : ContinuousOn g (Ioi 0) := hc.prodMk continuousOn_id
    exact cu.comp c (show MapsTo g (Ioi 0) {p | 0 < p.2} from fun _ hi => hi)
  cv := diag_cont φ hc cv (fun s => by simp [value])
  small i := (F (φ i)).small i
  d := ⟨fun i => (F (φ i)).d i,diag_cont φ hc cd
    (fun s => (F s).one.trans (F (φ 0)).one.symm)⟩
  one := (F (φ 0)).one

def zig := zigWith select select_cont (L.blend K) (L.base_cont K)
  (middle_cont L.cu K.cu) (joint L.cu K.cu L.cv K.cv) (by
    change Continuous (fun p : I × I => mix p.1 (L.d p.2) (K.d p.2))
    unfold mix
    fun_prop)

end Line
end JSP1045.Prym.Fan
#print axioms JSP1045.Prym.Fan.Line.zig
