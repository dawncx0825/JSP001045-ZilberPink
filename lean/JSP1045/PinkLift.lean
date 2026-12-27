import OAI.AlgebraicGeometry.ZilberPink.Pink.ComplexCharts
import JSP1045.PinkNormalOrbit
import JSP1045.PinkLevelMaps
import OAI.AlgebraicGeometry.ZilberPink.Pink.Countable
import OAI.AlgebraicGeometry.ZilberPink.AG.StalkCriterion

noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
open AlgebraicGeometry

variable {X Y : Type} [Var X] [Var Y] {G : Type} [Group G] {q : X → Y}
  {D : Datum} {J K : D.Level} {N : NeatModels}

theorem OrbitAction.fibres (A : OrbitAction G X)
    (ker : ∀ a b, q a = q b ↔ ∃ k, A.t k b = a) : TransitiveFibres q := by
  have iso (k : G) : IsoMorph (A.t k) :=
    IsoMorph.mk (A.alg k) (A.alg k⁻¹)
      (fun x => congrFun ((A.mul k k⁻¹).trans (show A.t (k*k⁻¹) = id by rw [mul_inv_cancel,A.one])) x)
      (fun x => congrFun ((A.mul k⁻¹ k).trans (show A.t (k⁻¹*k) = id by rw [inv_mul_cancel,A.one])) x)
  have tr : TransitiveFibres q := by
    intro a b e
    obtain ⟨k,h⟩ := (ker a b).mp e
    exact ⟨A.t k,iso k,funext fun x => (ker _ _).mpr ⟨k,rfl⟩,h⟩
  exact tr

theorem lift_dimension (hq : ProperMorph q) (sur : Function.Surjective q)
    (hn : NormalVar X) (tr : TransitiveFibres q) (x : X) (hx : SmoothPt x) :
    ∃ d, HasDim x d ∧ dimZ (connectedComponent (q x)) ≤ d := by
  let C := connectedComponent x
  have co := zo_connectedComponent x
  have cc := zc_connectedComponent x
  have cl : IsClopen (q '' C) :=
    ⟨hq.isProperMap.isClosedMap _ cc.isClosed,tr.isOpenMap hq sur _ co.isOpen⟩
  have eq : q '' C = connectedComponent (q x) :=
    Set.Subset.antisymm (hq.morph.continuous.image_connectedComponent_subset x)
      (cl.connectedComponent_subset (mem_image_of_mem q mem_connectedComponent))
  have hi : ZI (univ : Set C) := by
    rw [← imm_val.zi_image_iff,image_univ,Subtype.range_val]
    exact zi_connectedComponent_of_domain (fun u => (hn u).1) x
  let a : C := ⟨x,mem_connectedComponent⟩
  have sm : SmoothPt a := co.openImm_val.smoothPt_iff.mpr hx
  refine ⟨_,(co.openImm_val.holIsoAt a).hasDim_iff.mp (sm.hasDim hi),?_⟩
  have ed := imm_val.dimZ_image (univ : Set C)
  rw [image_univ,Subtype.range_val] at ed
  rw [← eq,← ed]
  exact dimZ_image_le hq.morph _

theorem lift_local (P : Pink.Space D J) (a : D.P.af) (x : D.X) (q : P → Y)
    (h : IsLocalHomeomorphOn (q ∘ P.proj a) ({x} : Set D.X)) :
    SmoothPt (P.proj a x) ∧ HolIsoAt (P.proj a) x := by
  have hm := D.manifold
  apply smoothPt_of_bijective_stalk (f := P.proj a) (hasDim_cdim x) (P.hol a x)
  apply P.stalk
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro z hz
  obtain ⟨e,he,eq⟩ := h z hz
  have cont : Continuous (P.proj a) :=
    P.quotient.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨e.source,e.open_source.mem_nhds he,.of_continuous_injective_isOpenMap
    (cont.comp continuous_subtype_val) ?_
    ((P.open_proj a).comp e.open_source.isOpenMap_subtype_val)⟩
  intro b c hbc
  apply Subtype.ext
  apply e.injOn b.property c.property
  rw [← eq]
  exact congrArg q hbc

def modelAction (H : NeatMaps N) (nj : DefinedOver.LevelNeat J.val) (hs : Stable J K) :
    OrbitAction K.val (N D J nj) :=
  let e := spaceHomeo (N D J nj)
  let f (t : Double D J → Double D J) := fun z => e (t (e.symm z))
  { t := fun k => f (shift hs k)
    one := by funext z; simp only [f,shift_one,id_eq,Homeomorph.apply_symm_apply]
    mul := by
      intro k l
      funext z
      simp only [f, Function.comp_apply,Homeomorph.symm_apply_apply,← shift_mul hs k l]
    fin := by
      rw [show (fun k => f (shift hs k)) = f ∘ shift hs from rfl,range_comp]
      exact (finite_shifts hs).image f
    alg := H.shift_on_model nj hs }

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.lift_dimension
#print axioms JSP1045.PinkBridge.lift_local
#print axioms JSP1045.PinkBridge.modelAction
