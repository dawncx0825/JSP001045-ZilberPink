import JSP1045.PrymNearGraph
import JSP1045.PrymNearGysin

/-! On a whole sufficiently small tube the projection of a graph of
a local time inverse is an open embedding and preserves the clock. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology Metric
open OAI.NumberTheory.Transcendence Betti Analytic

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [Plots X]
    (q : X → B) (j : C(ℂ,B)) (p : C(X,ℂ))
    {b : B} (t : B → ℂ)

def toSpace : C(Graph q j,X) := ⟨fun z => z.val.1,by fun_prop⟩

theorem graph_hol (eq : ∀ x, p x = t (q x)) (c : Continuous q)
    (jb : j 0 = b) (l : ∀ᶠ y in 𝓝 b, j (t y) = y)
    (r : ∀ᶠ z in 𝓝 0, t (j z) = z) (x : Graph q j) (hx : x.1.2 = 0)
    (hp : HolAt p x.1.1) : HolIsoAt (toSpace q j) x := by
  obtain ⟨e,he,f,g⟩ := graph_chart q j p b t eq c jb l r x hx
  have h1 : HolAt (toSpace q j) x := regAt_subtype_val.fst
  have h2 : (fun y => (y,p y)) =ᶠ[𝓝 x.val.1] fun y => (e.symm y).val := by
    have hit : x.val.1 ∈ e.target := f x ▸ e.map_source he
    filter_upwards [e.open_target.eventually_mem hit] with y hy
    apply Prod.ext
    · exact (f (e.symm y)).symm.trans (e.right_inv hy) |>.symm
    · exact (congrArg p (e.right_inv hy).symm).trans (g (e.symm y) (e.map_target hy))
  refine ⟨h1,e.symm,regAt_subtype.mpr ((regAt_id.prodMk hp).congr h2),?_,?_⟩
  · filter_upwards [e.open_source.eventually_mem he] with y hy
    exact (congrArg e.symm (f y).symm).trans (e.left_inv hy)
  · have hit : x.val.1 ∈ e.target := f x ▸ e.map_source he
    filter_upwards [e.open_target.eventually_mem hit] with y hy
    exact (f (e.symm y)).symm.trans (e.right_inv hy)

variable {Z : Type} [TopologicalSpace Z] [Plots Z]

lemma small_embedding (m : C(Z,ℂ)) (pr : IsProperMap m) (i : C(Z,X))
    (inj : ∀ z w, i z = i w → m z = m w → z = w)
    (iso : ∀ z, m z = 0 → HolIsoAt i z)
    (eq : ∀ z, m z = 0 → ∀ᶠ w in 𝓝 z, p (i w) = m w)
    (V : Set ℂ) (hv : V ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ ball (0:ℂ) r ⊆ V ∧
      IsOpenEmbedding (i.comp (subVal (m ⁻¹' ball 0 r))) ∧
      ∀ z, m z ∈ ball 0 r → HolIsoAt i z ∧ p (i z) = m z := by
  let S := interior {z | HolIsoAt i z ∧ p (i z) = m z}
  have mem (z) (hz : m z = 0) : z ∈ S :=
    mem_interior_iff_mem_nhds.mpr ((iso z hz).eventually.and (eq z hz))
  have v : (m '' Sᶜ)ᶜ ∈ 𝓝 (0:ℂ) :=
    (pr.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds
      (by rintro ⟨z,hz,e⟩;exact hz (mem z e))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hv v)
  have u (z) (e : m z ∈ ball 0 r) : HolIsoAt i z ∧ p (i z) = m z :=
    (interior_subset : S ⊆ {z | HolIsoAt i z ∧ p (i z) = m z}) (show z ∈ S from Classical.byContradiction fun n => (sub e).2 ⟨z,n,rfl⟩)
  refine ⟨r,hr,sub.trans inter_subset_left,IsOpenEmbedding.of_continuous_injective_isOpenMap
    (i.comp (subVal _)).continuous ?_ ?_,u⟩
  · intro z w e
    exact Subtype.ext (inj z w e ((u _ z.prop).2.symm.trans
      ((congrArg p e).trans (u _ w.prop).2)))
  · apply IsOpenMap.of_nhds_le
    intro z
    have g : HolIsoAt (subVal (m ⁻¹' ball 0 r)) z :=
      .subtype_val ((isOpen_ball.preimage m.continuous).mem_nhds z.prop)
    exact ((u _ z.prop).1.comp (f := subVal (m ⁻¹' ball 0 r)) g).map_nhds_eq.ge

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.graph_hol
#print axioms JSP1045.Prym.Near.small_embedding
