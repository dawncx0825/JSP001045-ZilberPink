import JSP1045.PrymNearPrepare
import JSP1045.PrymNearChannel

/-! Select the deleted nodes uniformly around a central parameter.
Properness excludes unexpected punctures. Closedness of the retained
node locus prevents any change of labels. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Filter Topology Metric Function
open OAI.NumberTheory.Transcendence Analytic
open scoped unitInterval

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace B]
    {a : S → B} {t : S → ℂ} {p : X → S} {d : X → X} {O : Set X}
    {J : Ribbon a t} {y : S}

def Windows.Deletes (W : Windows p d J) (O : Set X) : Prop :=
  ∀ (i : I) z, p z = J.j (i,0) →
    (z ∉ O ↔ ∃ k, z ∈ (W.w k).c.e.source ∧ ((W.w k).c.e z).2 = 0)

lemma RelativeChart.zero_of_fixed {x : X} (c : RelativeChart (a ∘ p) (t ∘ p) d x)
    {z} (m : z ∈ c.e.source) (hz : t (p z) = 0) (df : d z = z) :
    (c.e z).2 = 0 := by
  have q := (c.deck _ m).2
  rw [df] at q
  have w : (c.e z).2.1 = (c.e z).2.2 := congrArg (fun r => r.2.1) q
  have n : (c.e z).2.1 * (c.e z).2.2 = 0 := (c.value _ m).symm.trans hz
  rw [w] at n
  have b := mul_self_eq_zero.mp n
  exact Prod.ext (w.trans b) b

lemma RelativeChart.fixed_of_zero {x : X} (c : RelativeChart (a ∘ p) (t ∘ p) d x)
    {z} (m : z ∈ c.e.source) (hz : (c.e z).2 = 0) : d z = z := by
  apply c.e.injOn (c.deck _ m).1 m
  rw [(c.deck _ m).2]
  exact Prod.ext rfl (by change (c.e z).2.swap = (c.e z).2;rw [hz];rfl)

lemma Windows.Deletes.open_part {W : Windows p d J} (h : W.Deletes O)
    (z : W.Z) (zero : W.r z = 0) : W.loc z ∈ O := by
  by_contra n
  have q : p (W.loc z) = J.j (W.b z,0) := by rw [← zero]; exact z.prop.1
  obtain ⟨k,m,e⟩ := (h _ _ q).mp n
  apply z.prop.2
  refine ⟨(W.criterion k m).mpr ⟨m,?_,?_⟩,?_⟩
  · rw [(W.w k).c.axis _ m,Ribbon.axis_eq]
    exact (W.w k).near _
  · change ((W.w k).c.e (W.loc z)).2 ∈ _
    rw [e]
    exact mem_ball_self (half_pos (W.w k).pos)
  · change W.r z ∈ ball 0 J.δ
    rw [zero]
    exact mem_ball_self J.pos

variable [T2Space X] [Plots S] [Plots B]

theorem select_windows (hp : IsProperMap p) (cd : Continuous d) (hi : Involutive d)
    (op : IsOpen O) (cl : IsClosed {z | z ∈ O ∧ t (p z) = 0 ∧ d z = z})
    (iso : HolIsoAt (fun z => (a z,t z)) y) (zero : t y = 0)
    (hc : ∀ L ∈ 𝓝 (a y), ∃ V ∈ 𝓝 (a y), IsCompact V ∧ V ⊆ L)
    (fin : {z | p z = y ∧ z ∉ O}.Finite)
    (fix : ∀ x, t (p x) = 0 → x ∉ O → d x = x)
    (ch : ∀ x, p x = y → x ∉ O → Nonempty (RelativeChart (a ∘ p) (t ∘ p) d x)) :
    ∃ V ∈ 𝓝 y, ∀ γ : C(I,S), (∀ i, γ i ∈ V) → (∀ i, t (γ i) = 0) →
      ∃ (J : Ribbon a t) (W : Windows p d J), (∀ i, J.j (i,0) = γ i) ∧ W.Deletes O := by
  obtain ⟨U,u,V,v,δ,pos,h⟩ := strip iso zero
  let D := {z | p z = y ∧ z ∉ O}
  have : Finite D := fin.to_subtype
  obtain ⟨G,o,sep⟩ := fin.t2_separation
  let F := {z | z ∈ O ∧ t (p z) = 0 ∧ d z = z}
  have f (x : D) : x.val ∈ Fᶜ := fun w => x.prop.2 w.1
  have aux (x : D) : ∃ m : Prepared p a t d x.val U δ, m.c.e.source ⊆ G x ∩ Fᶜ := by
    obtain ⟨c⟩ := ch x x.prop.1 x.prop.2
    apply prepare hp.continuous cd hi _ c _ pos
    · exact inter_mem ((o x).2.mem_nhds (o x).1) (cl.isOpen_compl.mem_nhds (f x))
    · rw [x.prop.1]; exact hc
    · rw [x.prop.1]; exact u
  choose m sub using aux
  have nv : ∀ᶠ z in 𝓝 y, ∀ x : D, a z ∈ interior (m x).V := by
    apply eventually_all.mpr
    intro x
    apply iso.holAt.fst.continuousAt.eventually
    exact isOpen_interior.eventually_mem (show a y ∈ interior (m x).V by
      rw [← x.prop.1];exact (m x).near)
  let Z := Oᶜ ∩ (⋃ x, (m x).c.e.source)ᶜ
  have cz : IsClosed Z := op.isClosed_compl.inter
    (isOpen_iUnion fun x => (m x).c.e.open_source).isClosed_compl
  have no : y ∈ (p '' Z)ᶜ := by
    rintro ⟨x,hx,e⟩
    let k : D := ⟨x,e,hx.1⟩
    exact hx.2 (mem_iUnion.mpr ⟨k,(m k).c.mem⟩)
  refine ⟨V ∩ ({z | ∀ x : D, a z ∈ interior (m x).V} ∩ (p '' Z)ᶜ),
    inter_mem v (inter_mem nv ((hp.isClosedMap Z cz).isOpen_compl.mem_nhds no)),?_⟩
  intro γ hv ht
  obtain ⟨J,k⟩ := h γ (fun i => (hv i).1) ht
  let W : Windows p d J := ⟨D,this,Subtype.val,
    fun x => (m x).window k (fun i => (hv i).2.1 x),
    fun i j ne => (sep i.prop j.prop (fun e => ne (Subtype.ext e))).mono
      ((sub i).trans inter_subset_left) ((sub j).trans inter_subset_left)⟩
  refine ⟨J,W,k.2.1,?_⟩
  intro i z e
  have l : p z = γ i := e.trans (k.2.1 i)
  have tz : t (p z) = 0 := l ▸ ht i
  constructor
  · intro n
    have r : z ∈ ⋃ x, (m x).c.e.source :=
      Classical.byContradiction fun r => (hv i).2.2 ⟨z,⟨n,r⟩,l⟩
    obtain ⟨x,hx⟩ := mem_iUnion.mp r
    exact ⟨x,hx,(m x).c.zero_of_fixed hx tz (fix z tz n)⟩
  · rintro ⟨x,hx,q⟩ nz
    exact (sub x hx).2 ⟨nz,tz,(m x).c.fixed_of_zero hx q⟩

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.select_windows
