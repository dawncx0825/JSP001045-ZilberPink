import JSP1045.PrymNearEndChart

/-! A whole system of windows induces the desired corner system
at every endpoint of the parameter path. -/
noncomputable section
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

lemma center_unique (V : Window p d J x) {y z : Y}
    (hy : f y ∈ V.c.e.source) (hz : f z ∈ V.c.e.source)
    (my : m y = 0) (mz : m z = 0)
    (ey : (V.c.e (f y)).2 = 0) (ez : (V.c.e (f z)).2 = 0) : y = z := by
  apply H.emb.injective
  refine Prod.ext ?_ (my.trans mz.symm)
  apply V.c.e.injOn hy hz
  exact Prod.ext (by rw [V.c.axis _ hy,V.c.axis _ hz,H.axis_eq,H.axis_eq]) (ey.trans ez.symm)

theorem corners (del : W.Deletes O) (defD : ∀ y, y ∈ D ↔ m y = 0 ∧ f y ∉ O)
    (fin : N.Finite) (sub : D ⊆ N) (fix : ∀ z ∈ N, m z = 0 ∧ d (f z) = f z) :
    ∃ P : Corners m u D N, ∀ z, z ∈ P.A ↔ (f z,m z) ∈ W.A := by
  have az (y : D) : m y = 0 := ((defD y).mp y.prop).1
  have aux (y : D) : ∃ k, f y ∈ (W.w k).c.e.source ∧ ((W.w k).c.e (f y)).2 = 0 :=
    (del i (f y) (by rw [H.axis,az])).mp ((defD y).mp y.prop).2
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
    have n : f z ∉ O := (del i _ (by rw [e];exact a : p (f z) = J.j (i,0))).mpr ⟨l,s,c⟩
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
#print axioms JSP1045.Prym.Near.Endpoint.corners
