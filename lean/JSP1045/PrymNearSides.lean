import JSP1045.PrymNearShell

/-! The two collars are disjoint and exchanged by the involution. -/
noncomputable section
namespace JSP1045.Prym.Near.Corners.Refines
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} {C L : Corners p d D N} {t : ℂ}
    (h : L.Refines C) (small : ∀ i, ‖t‖ < (L.c i).a^2)
    (hd : Involutive d) (e : ∀ x, p (d x) = p x)

def flip (L : Corners p d D N) (hd : Involutive d) (e : ∀ x, p (d x) = p x) (t : ℂ) :=
  act (L.deck hd) (L.deck_over hd e) t

def side (h : L.Refines C) (small : ∀ i, ‖t‖ < (L.c i).a^2)
    (hd : Involutive d) (e : ∀ x, p (d x) = p x) (i : D × Bool) :
    C(L.shell C i.1,fiber L.clock t) :=
  if i.2 then (flip L hd e t).comp (h.first small i.1) else h.first small i.1

include h small hd e

lemma side_open (i : D × Bool) : IsOpenEmbedding (h.side small hd e i) := by
  have f := h.open_first small i.1
  let u := flip L hd e t
  have v : Involutive u := fun y => Subtype.ext (Subtype.ext (hd y.val.val))
  let g : fiber L.clock t ≃ₜ fiber L.clock t := ⟨⟨u,u,v,v⟩,u.continuous,u.continuous⟩
  unfold side
  split
  · exact g.isOpenEmbedding.comp f
  · exact f

lemma side_outer (i : D × Bool) {y : fiber L.clock t} (hy : y ∈ range (h.side small hd e i)) :
    y.val.val ∈ (C.c i.1).outer := by
  obtain ⟨w,rfl⟩ := hy
  unfold side
  split
  · exact (C.c i.1).swap_outer ((C.c i.1).param_outer _ _)
  · exact (C.c i.1).param_outer _ _

lemma opposite (i : D) :
    Disjoint (range (h.side small hd e (i,false))) (range (h.side small hd e (i,true))) := by
  rw [disjoint_left]
  rintro y hy ⟨w,rfl⟩
  obtain ⟨_,q⟩ := (h.range_first small i _).mp hy
  let c := C.c i
  change ‖(c.e (d (c.param t (h.inc small i w)))).2‖ < _ at q
  rw [(c.chart _ (c.param_outer _ _).1).2.2,c.coord] at q
  exact (not_le.mpr q) w.prop.1

lemma side_disjoint : Pairwise (fun i k =>
    Disjoint (range (h.side small hd e i)) (range (h.side small hd e k))) := by
  rintro ⟨i,b⟩ ⟨l,v⟩ ne
  by_cases a : i = l
  · subst l
    cases b <;> cases v
    · contradiction
    · exact h.opposite small hd e i
    · exact (h.opposite small hd e i).symm
    · contradiction
  exact disjoint_left.mpr fun _ a' b => disjoint_left.mp (C.sep a)
    (h.side_outer small hd e _ a') (h.side_outer small hd e _ b)

lemma side_reach {i : D} (y : fiber L.clock t) (hy : y.val.val ∈ (C.c i).outer) :
    ∃ k, y ∈ range (h.side small hd e k) := by
  let c := C.c i
  by_cases s : ‖(c.e y.val.val).2‖ < (L.c i).a
  · exact ⟨(i,false),(h.range_first small i y).mpr ⟨hy,s⟩⟩
  have u : ‖(c.e y.val.val).1‖ < (L.c i).a := by
    by_contra! a
    have w : ‖(c.e y.val.val).1‖ * ‖(c.e y.val.val).2‖ < (L.c i).a^2 := by
      rw [← norm_mul,← (c.chart _ hy.1).1,show p y.val.val = t from y.prop]
      exact small i
    rw [pow_two] at w
    exact (not_le.mpr w) (mul_le_mul a (le_of_not_gt s) (L.c i).positive.le (norm_nonneg _))
  have q : ‖(c.e (d y.val.val)).2‖ < (L.c i).a := by rw [(c.chart _ hy.1).2.2];exact u
  obtain ⟨w,hw⟩ := (h.range_first small i (flip L hd e t y)).mpr ⟨c.swap_outer hy,q⟩
  exact ⟨(i,true),w,(congrArg (flip L hd e t) hw).trans (Subtype.ext (Subtype.ext (hd y.val.val)))⟩

end JSP1045.Prym.Near.Corners.Refines
#print axioms JSP1045.Prym.Near.Corners.Refines.side_reach
#print axioms JSP1045.Prym.Near.Corners.Refines.side_disjoint
