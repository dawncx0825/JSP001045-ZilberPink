import JSP1045.PrymNearVariable
import JSP1045.PrymNearPath

/-! A path of time sections and its total cut space. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Filter Topology Metric Function
open OAI.NumberTheory.Transcendence Betti MumfordTate.M
open scoped unitInterval

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace B]
    {a : S → B} {t : S → ℂ}

lemma motion_of_proper {r : C(X,ℂ)} {b : C(X,I)}
    (hp : IsProperMap r) (h : ∀ x, r x = 0 → Slides r b x) :
    ∃ V ∈ 𝓝 (0 : ℂ), IsClosed V ∧ Motion r b V := by
  have op : IsOpen {x | Slides r b x} := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨g,hg⟩
    have m := (continuous_id.prodMk b.continuous).tendsto x
    exact (m.eventually (eventually_eventually_nhds.mpr hg)).mono fun _ q => ⟨g,q⟩
  let F := {x | Slides r b x}ᶜ
  have z : 0 ∈ (r '' F)ᶜ := by
    rintro ⟨x,hx,e⟩
    exact hx (h _ e)
  obtain ⟨δ,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hp.isClosedMap F op.isClosed_compl).isOpen_compl.mem_nhds z)
  exact ⟨closedBall 0 δ,closedBall_mem_nhds _ pos,isClosed_closedBall,
    hp.isCompact_preimage (isCompact_closedBall ..),fun x hx =>
      Classical.byContradiction fun n => sub hx ⟨x,n,rfl⟩⟩

structure Ribbon (a : S → B) (t : S → ℂ) where
  j : C(I × ℂ,S)
  q : C(I,B)
  δ : ℝ
  pos : 0 < δ
  axis : ∀ w, a (j w) = q w.1
  right : ∀ w, ‖w.2‖ < δ → t (j w) = w.2
  left : ∀ i, ∀ᶠ z in 𝓝 (j (i,0)), ∀ k, a z = q k → j (k,t z) = z

namespace Ribbon

variable (J : Ribbon a t) (p : X → S) (A : Set (X × ℂ))

def slab := {z : X × (I × ℂ) | p z.1 = J.j z.2 ∧ (z.1,z.2.2) ∈ A}

def r : C(J.slab p A,ℂ) := ⟨fun z => z.val.2.2,continuous_subtype_val.snd.snd⟩
def b : C(J.slab p A,I) := ⟨fun z => z.val.2.1,continuous_subtype_val.snd.fst⟩
def base : C(J.slab p A,X) := ⟨fun z => z.val.1,continuous_subtype_val.fst⟩

lemma section_eq (z : J.slab p A) : p (J.base p A z) = J.j (J.b p A z,J.r p A z) := z.prop.1

lemma proper [T2Space S] (hp : IsProperMap p) (cl : IsClosed A) : IsProperMap (J.r p A) := by
  have hc : IsClosed (J.slab p A) := (isClosed_eq (hp.continuous.comp continuous_fst)
    (J.j.continuous.comp continuous_snd)).inter (cl.preimage
      (continuous_fst.prodMk continuous_snd.snd))
  let k := fun z : J.slab p A => z.val.2
  have pk : IsProperMap k := by
    refine isProperMap_of_comp_of_inj (g := fun w => (J.j w,w)) continuous_subtype_val.snd
      (J.j.continuous.prodMk continuous_id) ?_ (fun _ _ h => (Prod.mk.inj h).2)
    have hh : IsProperMap (fun z : J.slab p A => (p z.val.1,z.val.2)) :=
      (hp.prodMap isProperMap_id).comp hc.isProperMap_subtypeVal
    exact (show (fun w => (J.j w,w)) ∘ k = fun z => (p z.val.1,z.val.2)
      from funext fun z => Prod.ext z.prop.1.symm rfl).symm ▸ hh
  exact isProperMap_snd_of_compactSpace.comp pk

variable {p A} {J} {z : J.slab p A}

lemma slides_of_lift (g : J.slab p A × I → X)
    (h : ∀ᶠ w in 𝓝 (z,J.b p A z), ContinuousAt g w ∧
      p (g w) = J.j (w.2,J.r p A w.1) ∧ (g w,J.r p A w.1) ∈ A ∧
      (w.2 = J.b p A w.1 → g w = J.base p A w.1)) : Slides (J.r p A) (J.b p A) z := by
  classical
  let k := fun w : J.slab p A × I => (g w,w.2,J.r p A w.1)
  let f := fun w => if e : k w ∈ J.slab p A then (⟨_,e⟩ : J.slab p A) else z
  have E : ∀ᶠ w in 𝓝 (z,J.b p A z), (f w).val = k w := by
    filter_upwards [h] with w hw
    have e : k w ∈ J.slab p A := ⟨hw.2.1,hw.2.2.1⟩
    simp [f,e]
  refine ⟨f,?_⟩
  filter_upwards [h,E,eventually_eventually_nhds.mpr E] with w hw he ev
  refine ⟨?_,congrArg (fun y => y.2.1) he,congrArg (fun y => y.2.2) he,
    fun e => Subtype.ext (he.trans (Prod.ext (hw.2.2.2 e) (Prod.ext e rfl)))⟩
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  have c : ContinuousAt k w := hw.1.prodMk
    (continuousAt_snd.prodMk ((J.r p A).continuous.continuousAt.comp continuousAt_fst))
  exact c.congr (Filter.EventuallyEq.symm ev)

lemma slides_interior (hz : (J.base p A z,J.r p A z) ∈ interior A)
    (m : CanMove p ∅ (J.base p A z)) : Slides (J.r p A) (J.b p A) z := by
  obtain ⟨g,hg⟩ := CanMove.iff_exists.mp m
  let k := fun w : J.slab p A × I => (J.base p A w.1,J.j (w.2,J.r p A w.1))
  have c : Continuous k := ((J.base p A).continuous.comp continuous_fst).prodMk
    (J.j.continuous.comp (continuous_snd.prodMk ((J.r p A).continuous.comp continuous_fst)))
  rw [J.section_eq p A z] at hg
  have h := (c.tendsto (z,J.b p A z)).eventually hg
  have t : ContinuousAt (fun w => (g (k w),J.r p A w.1)) (z,J.b p A z) :=
    (h.self_of_nhds.1.comp c.continuousAt).prodMk ((J.r p A).continuous.continuousAt.comp continuousAt_fst)
  have q : g (k (z,J.b p A z)) = J.base p A z := h.self_of_nhds.2.2.2 (J.section_eq p A z).symm
  have n := t.preimage_mem_nhds (show A ∈ 𝓝 (g (k (z,J.b p A z)),J.r p A z) from
    by rw [q];exact mem_interior_iff_mem_nhds.mp hz)
  apply slides_of_lift (g ∘ k)
  filter_upwards [h,n] with w hw v
  refine ⟨hw.1.comp c.continuousAt,hw.2.1,v,fun e => hw.2.2.2 ?_⟩
  change J.j (w.2,J.r p A w.1) = p (J.base p A w.1)
  rw [e,J.section_eq p A]

end Ribbon
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Ribbon.slides_interior
#print axioms JSP1045.Prym.Near.motion_of_proper
