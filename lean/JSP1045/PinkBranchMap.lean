import JSP1045.PinkBranches

/-! Descend connected-domain coordinates and transport the paired
dimension bound through changes of rational representatives. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
open _root_.AlgebraicGeometry

def BranchBound (B : Branches) : Prop :=
  ∀ {m n : PointedDomain} (f : m.Hom n) (u : m.dom) (d : ℕ), HasDim u d →
    dimZ (range fun v : m.dom => ((B m).f v,(B n).f (f.onDom v))) ≤ d

variable {B : Branches} {D E : Datum}

theorem BranchBound.single (h : BranchBound B) (m : PointedDomain) :
    ∃ d, (∀ u : m.dom, HasDim u d) ∧ dimZ (range (B m).f) ≤ d := by
  have := m.connected
  have := m.manifold
  have dm (u : m.dom) : HasDim u (cdim m.pt) := hasDim_iff.mpr
    (((IsLocallyConstant.iff_eventually_eq _).mpr cdim_eventually).apply_eq_of_preconnectedSpace u m.pt)
  let g : m.Hom m := ⟨Datum.Hom.id m.D,fun _ hu => hu⟩
  refine ⟨_,dm,(dimZ_mono ?_).trans ((dimZ_image_le morph_fst _).trans (h g m.pt _ (dm m.pt)))⟩
  rintro _ ⟨u,rfl⟩
  exact ⟨_,mem_range_self u,rfl⟩

namespace Partition
variable (P : Partition B D)
abbrev m (i : P.I) : PointedDomain := ⟨D,P.x i⟩
abbrev π (i : P.I) : (P.m i).dom → Double D P.J := sheet P.J (P.a i) (P.x i)

theorem identify (a : D.P.af) (x : D.X) :
    ∃ (i : P.I) (g : D.P.pts ℚ), D.rationalLift g • x ∈ connectedComponent (P.x i) ∧
      ∀ y, proj D P.J a y = proj D P.J (P.a i) (D.rationalLift g • y) := by
  obtain ⟨i,v,e⟩ := P.cover (proj D P.J a x)
  obtain ⟨g,hg,k⟩ := (proj_eq P.J x v.val a (P.a i)).mp e.symm
  exact ⟨i,g,hg.symm ▸ v.property,fun _ => (proj_eq P.J ..).mpr ⟨g,rfl,k⟩⟩

theorem joined (h : BranchBound B) :
    ∃ A : Coordinates D P.J, ∀ i, ∃ j : (B (P.m i)).Y → A.target,
      Morph j ∧ ∀ u, A.f (P.π i u) = j ((B (P.m i)).f u) := by
  let X (i : P.I) := (B (P.m i)).Y
  obtain ⟨Z,w,j,_,qz,hj,cj,_⟩ := finite_union X
    (fun i => normalVar_of_smooth (B (P.m i)).smooth) (fun i => (B (P.m i)).qp)
  have sz : Smooth (model Z).π := by
    apply AG.smooth_iff.mpr
    intro z
    obtain ⟨i,x,rfl⟩ := cj z
    exact (hj i).1.smoothPt_iff.mp (AG.smooth_iff.mp (B (P.m i)).smooth x)
  choose k t ht using P.cover
  let F (z) := j (k z) ((B (P.m (k z))).f (t z))
  have es (i) (u : (P.m i).dom) : F (P.π i u) = j i ((B (P.m i)).f u) := by
    have aux (a) (v : (P.m a).dom) (e : P.π a v = P.π i u) :
        j a ((B (P.m a)).f v) = j i ((B (P.m i)).f u) := by
      obtain rfl := P.disjoint a i v u e
      exact congrArg _ (aligned_invariant B P.J _ _ (P.aligned a) v u e)
    exact aux _ _ (ht _)
  have es' (i) : F ∘ P.π i = j i ∘ (B (P.m i)).f := funext (es i)
  refine ⟨{ target := Z, varInst := w, smooth := sz, qp := qz, f := F
            I := P.I, finite := P.finite, a := P.a, x := P.x
            cover := P.cover, disjoint := P.disjoint, immersion := ?_, proper := ?_,
            dimension := ?_ },fun i => ⟨j i,(hj i).1.morph,es i⟩⟩
  · intro i u
    change HolImmersionAt (F ∘ P.π i) u
    rw [es']
    exact ((hj i).1.holIsoAt _).holImmersionAt.comp ((B (P.m i)).imm u)
  · intro i C hc
    obtain ⟨L,hl,e⟩ := branch_compact B P.J (P.a i) (P.x i) _
      ((hj i).2.properMorph.isProperMap.isCompact_preimage hc)
    refine ⟨L,hl,fun u hu => e u ?_⟩
    change j i ((B (P.m i)).f u) ∈ C
    rw [← es]; exact hu
  · intro i
    obtain ⟨d,dm,hd⟩ := h.single (P.m i)
    refine ⟨d,dm,?_⟩
    change dimZ (range (F ∘ P.π i)) ≤ d
    rw [es',range_comp]
    exact (dimZ_image_le (hj i).1.morph _).trans hd

end Partition
end JSP1045.PinkBridge
open JSP1045.PinkBridge
#print axioms Partition.joined
