import JSP1045.PrymNearRechart
import JSP1045.PrymNearEndCut

/-! Uniform windows when only the pullback of the central curve carries
the labels of the punctures. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Filter Topology Metric Function
open OAI.NumberTheory.Transcendence Analytic
open scoped unitInterval

variable {X S B T : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace B]
    [TopologicalSpace T] {a : S → B} {t : S → ℂ} {p : X → S} {d : X → X}
    {J R : Ribbon a t} {O : Set (T × X)} {γ : I → T}

def Windows.Trims (W : Windows p d J) (O : Set (T × X)) (γ : I → T) : Prop :=
  ∀ (i : I) z, p z = J.j (i,0) →
    ((γ i,z) ∉ O ↔ ∃ k, z ∈ (W.w k).c.e.source ∧ ((W.w k).c.e z).2 = 0)

lemma Windows.Trims.open_part {W : Windows p d J} (h : W.Trims O γ)
    (z : W.Z) (zero : W.r z = 0) : (γ (W.b z), W.loc z) ∈ O := by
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

theorem Windows.Trims.change {W : Windows p d J} (del : W.Trims O γ)
    (h : ∀ i, J.j (i,0) = R.j (i,0)) :
    ∃ V : Windows p d R, V.Trims O γ := by
  obtain ⟨δ,pos,eq⟩ := Ribbon.same h
  exact ⟨⟨W.ι,W.fin,W.x,fun i => (W.w i).change h pos eq,W.sep⟩,
    fun i z k => del i z (k.trans (h i).symm)⟩

variable [T2Space X] [Plots S] [Plots B]
    (l : C(T,S)) (b : T)

theorem trim_windows (hp : IsProperMap p) (cd : Continuous d) (hi : Involutive d)
    (om : IsClosed {v : T × X | p v.2 = l v.1 ∧ v ∉ O})
    (cl : IsClosed {v : T × X | p v.2 = l v.1 ∧ v ∈ O ∧ d v.2 = v.2})
    (iso : HolIsoAt (fun z => (a z,t z)) (l b)) (zero : ∀ x, t (l x) = 0)
    (hc : ∀ L ∈ 𝓝 (a (l b)), ∃ V ∈ 𝓝 (a (l b)), IsCompact V ∧ V ⊆ L)
    (fin : {z | p z = l b ∧ (b,z) ∉ O}.Finite)
    (fix : ∀ x z, p z = l x → (x,z) ∉ O → d z = z)
    (ch : ∀ x, p x = l b → (b,x) ∉ O → Nonempty (RelativeChart (a ∘ p) (t ∘ p) d x)) :
    ∃ V ∈ 𝓝 b, ∀ γ : C(I,T), (∀ i, γ i ∈ V) →
      ∃ (J : Ribbon a t) (W : Windows p d J), (∀ i, J.j (i,0) = l (γ i)) ∧ W.Trims O γ := by
  obtain ⟨U,u,V,v,δ,pos,h⟩ := strip iso (zero b)
  let D := {z | p z = l b ∧ (b,z) ∉ O}
  have : Finite D := fin.to_subtype
  obtain ⟨G,o,sep⟩ := fin.t2_separation
  let F := {v : T × X | p v.2 = l v.1 ∧ v ∈ O ∧ d v.2 = v.2}
  have f (x : D) : (b,x.val) ∈ Fᶜ := fun w => x.prop.2 w.2.1
  have aux (x : D) : ∃ (m : Prepared p a t d x.val U δ) (K : Set T),
      K ∈ 𝓝 b ∧ m.c.e.source ⊆ G x ∧ K ×ˢ m.c.e.source ⊆ Fᶜ := by
    obtain ⟨c⟩ := ch x x.prop.1 x.prop.2
    obtain ⟨K,hk,L,hl,cov⟩ := mem_nhds_prod_iff.mp (cl.isOpen_compl.mem_nhds (f x))
    obtain ⟨m,hm⟩ := prepare hp.continuous cd hi (by rw [x.prop.1];exact hc) c
      (by rw [x.prop.1];exact u) pos _ (inter_mem ((o x).2.mem_nhds (o x).1) hl)
    exact ⟨m,K,hk,hm.trans inter_subset_left,(Set.prod_mono Subset.rfl
      (hm.trans inter_subset_right)).trans cov⟩
  choose m K hk sub avoid using aux
  have near : ∀ᶠ z in 𝓝 b, ∀ x : D, z ∈ K x := eventually_all.mpr hk
  have nv : ∀ᶠ z in 𝓝 (l b), ∀ x : D, a z ∈ interior (m x).V := by
    apply eventually_all.mpr
    intro x
    apply iso.holAt.fst.continuousAt.eventually
    exact isOpen_interior.eventually_mem (show a (l b) ∈ interior (m x).V by
      rw [← x.prop.1];exact (m x).near)
  let Z := {v : T × X | p v.2 = l v.1 ∧ v ∉ O} ∩
    Prod.snd ⁻¹' (⋃ x, (m x).c.e.source)ᶜ
  have cz : IsClosed Z := om.inter
    ((isOpen_iUnion fun x => (m x).c.e.open_source).isClosed_compl.preimage continuous_snd)
  have no : (b,l b) ∈ (Prod.map id p '' Z)ᶜ := by
    rintro ⟨⟨w,x⟩,hx,e⟩
    obtain ⟨e₀,ey⟩ := Prod.mk.inj (show (w,p x) = (b,l b) from e)
    subst w
    let k : D := ⟨x,ey,hx.1.2⟩
    exact hx.2 (mem_iUnion.mpr ⟨k,(m k).c.mem⟩)
  have n := ((isProperMap_id.prodMap hp).isClosedMap Z cz).isOpen_compl.mem_nhds no
  refine ⟨_,inter_mem (l.continuous.continuousAt.preimage_mem_nhds (inter_mem v nv))
    (inter_mem near ((continuous_id.prodMk l.continuous).continuousAt.preimage_mem_nhds n)),?_⟩
  intro γ hv
  obtain ⟨J,k⟩ := h (l.comp γ) (fun i => (hv i).1.1) (fun i => zero _)
  let W : Windows p d J := ⟨D,this,Subtype.val,
    fun x => (m x).window k (fun i => (hv i).1.2 x),
    fun i j ne => (sep i.prop j.prop (fun e => ne (Subtype.ext e))).mono (sub i) (sub j)⟩
  refine ⟨J,W,k.2.1,?_⟩
  intro i z e
  have m₁ : p z = l (γ i) := e.trans (k.2.1 i)
  have tz : t (p z) = 0 := m₁ ▸ zero _
  constructor
  · intro n
    have r : z ∈ ⋃ x, (m x).c.e.source :=
      Classical.byContradiction fun r => (hv i).2.2 ⟨(γ i,z),⟨⟨m₁,n⟩,r⟩,Prod.ext rfl m₁⟩
    obtain ⟨x,hx⟩ := mem_iUnion.mp r
    exact ⟨x,hx,(m x).c.zero_of_fixed hx tz (fix _ _ m₁ n)⟩
  · rintro ⟨x,hx,q⟩ nz
    exact avoid x (show (γ i,z) ∈ _ from ⟨(hv i).2.1 x,hx⟩) ⟨m₁,nz,(m x).c.fixed_of_zero hx q⟩

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.trim_windows

namespace JSP1045.Prym.Near.Endpoint
open Set Filter Topology Metric Function
open scoped unitInterval

variable {X Y S B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] [TopologicalSpace B] {a : S → B} {t : S → ℂ}
    {p : X → S} {d : X → X} {J : Ribbon a t} {i : I}
    {m : C(Y,ℂ)} {u : C(Y,Y)} {f : C(Y,X)} {x : X}
    (H : Endpoint p d J i m u f) {W : Windows p d J}
    {O : Set X} {D N : Set Y}
include H

theorem corners_at (del : ∀ z, p z = J.j (i,0) →
    (z ∉ O ↔ ∃ k, z ∈ (W.w k).c.e.source ∧ ((W.w k).c.e z).2 = 0)) (defD : ∀ y, y ∈ D ↔ m y = 0 ∧ f y ∉ O)
    (fin : N.Finite) (sub : D ⊆ N) (fix : ∀ z ∈ N, m z = 0 ∧ d (f z) = f z) :
    ∃ P : Corners m u D N, ∀ z, z ∈ P.A ↔ (f z,m z) ∈ W.A := by
  have az (y : D) : m y = 0 := ((defD y).mp y.prop).1
  have aux (y : D) : ∃ k, f y ∈ (W.w k).c.e.source ∧ ((W.w k).c.e (f y)).2 = 0 :=
    (del (f y) (by rw [H.axis,az])).mp ((defD y).mp y.prop).2
  choose k src coord using aux
  have inj : Injective k := by
    intro y z e
    have s := src y
    have c := coord y
    rw [e] at s c
    exact Subtype.ext (H.center_unique _ s (src z) (az y) (az z) c (coord z))
  have sur : Surjective k := by
    intro l
    let V := W.w l
    have o : (0 : ℂ × ℂ) ∈ ball 0 V.R := mem_ball_self V.pos
    have a : p (V.c.e.symm (J.q i,0)) = J.j (i,0) := by simpa using V.level i 0 o
    obtain ⟨z,e,h⟩ := H.full _ _ a
    have s : f z ∈ V.c.e.source := by rw [e];exact V.c.e.map_target (V.room' o)
    have c : (V.c.e (f z)).2 = 0 := by rw [e,V.c.e.right_inv (V.room' o)]
    have n : f z ∉ O := (del _ (by rw [e];exact a : p (f z) = J.j (i,0))).mpr ⟨l,s,c⟩
    let y : D := ⟨z,(defD z).mpr ⟨h,n⟩⟩
    exact ⟨y,Classical.byContradiction fun ne => disjoint_left.mp (W.sep ne) (src y) s⟩
  choose c ex cut using fun y : D => H.patch (W.w (k y)) y (src y) (az y) (coord y)
  have sep : Pairwise (fun y z => Disjoint (c y).outer (c z).outer) :=
    fun y z n => disjoint_left.mpr fun _ h h' =>
      disjoint_left.mp (W.sep (inj.ne n)) (ex y h) (ex z h')
  have only (y : D) z (h : z ∈ (c y).outer) (n : z ∈ N) : z = y.val := by
    have s : f z ∈ (W.w (k y)).c.e.source := ex y h
    obtain ⟨mz,df⟩ := fix z n
    have t0 : t (p (f z)) = 0 := (H.time_eq z (by rw [mz,norm_zero];exact J.pos)).trans mz
    exact H.center_unique _ s (src y) mz (az y) ((W.w _).c.zero_of_fixed s t0 df) (coord y)
  refine ⟨⟨fin.subset sub,sub,c,sep,only⟩,fun z => ?_⟩
  change (¬ z ∈ ⋃ y, (c y).inner) ↔ ¬ (f z ∈ ⋃ l, (W.w l).inner ∧ m z ∈ ball 0 J.δ)
  apply not_congr
  rw [mem_iUnion,mem_iUnion]
  constructor
  · rintro ⟨y,h⟩
    exact ⟨⟨k y,((cut y z).mp h).1⟩,((cut y z).mp h).2⟩
  · rintro ⟨⟨l,h⟩,n⟩
    obtain ⟨y,rfl⟩ := sur l
    exact ⟨y,(cut y z).mpr ⟨h,n⟩⟩

end JSP1045.Prym.Near.Endpoint
#print axioms JSP1045.Prym.Near.Endpoint.corners_at
