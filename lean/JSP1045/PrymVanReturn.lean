import JSP1045.PrymVanSlitDual

/-! A linear functional invariant under every transported meridian
extends over the punctured pencil. At infinity the deck transformation
acts as minus the identity on the quotient, so the functional is zero. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti Pencil Milnor Curves Plane VanPacket Module
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {N : Set (F.PB s)} {a b c : F.good}
    {Y P : Type} [TopologicalSpace Y] [TopologicalSpace P] {G : VanPacket Y P}
    {D : Deck F}

lemma Deck.Ambient.neg (hd : D.Ambient) (x : cohom ℚ (F.Y a) 1) :
    toKernel F a (D.star a x) = -toKernel F a x := by
  rw [eq_neg_iff_add_eq_zero,← map_add,← hd]
  rw [map_add,D.star_sq,add_comm]

lemma Turn.pull {r : ℝ} (t : Turn F G s r a)
    (q : Path a a) (e : ∀ i, (q i).val = line s (spin r i))
    (x : cohom ℚ (F.Y a) 1) :
    pullH ℚ t.deck 1 (pullH ℚ (F.route q) 1 x) = x := by
  let f : C(G.probe (t.disk.comp opposite),F.probe q.toContinuousMap) :=
    ⟨fun z => ⟨(t.scale z,z.val.2),(t.base_eq z).trans (e _).symm⟩,by fun_prop⟩
  obtain ⟨u,v,w⟩ := probe_ends q x
  apply (pullH_bijective ℚ _ t.equiv 1).1
  have h := disk_turn t.disk opposite opposite_eq (Collapses.convex (convex_closedBall ..) _)
    rfl (congrArg t.disk opposite_eq.symm) f
    ((F.atFiber _ 0 q.source).comp t.start)
    ((F.atFiber _ 1 q.target).comp (t.deck.comp t.start))
    (fun y => Subtype.ext (Prod.ext (t.initial y) rfl))
    (fun y => Subtype.ext (Prod.ext (t.final y) rfl)) u
  rw [pullH_comp_apply,pullH_comp_apply,pullH_comp_apply] at h
  rw [← w,← v]
  exact h.symm

namespace PencilH1
variable (p : PencilH1 F s N)
include p

lemma reads_all (φ : kernel F c → ℚ)
    (fixed : ∀ z ∈ N, ∀ ε, ∀ m : Meridian F.good (line s (F.pr s z)) ε,
      ∀ g : πpath m.base c, ∀ x, φ (action g (action m.loop x)) = φ (action g x)) :
    Reads F s φ univ := by
  refine Plane.cut _ _ p.finite ?_ ?_ p.joins_reads .univ
  · intro U u d
    exact reads_clean (fun _ h => p.eval_bijective u d h 1) (fun _ _ => p.path u)
  rintro _ ⟨z,hz,rfl⟩
  let V := ((line s ⁻¹' F.good)ᶜ \ {F.pr s z})ᶜ
  have n : V ∈ 𝓝 (F.pr s z) :=
    (p.cofinite.sdiff (t := {F.pr s z})).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  refine ⟨V,n,fun U sub r h => ?_⟩
  obtain ⟨ε,-,m,hm⟩ := p.circle hz (r.isOpen.mem_nhds h) one_pos
  refine p.reads_slit m (p.bad _ hz) r (fun _ k => ?_) ?_ (fixed z hz ε m)
  · exact not_not.mp fun bad => sub k.1 ⟨bad,k.2⟩
  · intro i
    refine ⟨rfl,(hm i).mem,?_⟩
    intro bad
    have e : line s (F.pr s z) = (m.circle i).val :=
      (congrArg (line s) (show (m.circle i).val.2 = _ from bad).symm).trans (hm i).base_eq
    exact p.bad _ hz (e.symm ▸ (m.circle i).prop)

theorem large_neg (R : Rescale D G s) (hd : D.Ambient) :
    ∃ b : F.good, ∃ q : Path b b, (∀ i, F.Over s univ (q i)) ∧
      ∀ x : kernel F b, action (.mk q) x = -x := by
  obtain ⟨K,hK⟩ := (p.cofinite.image norm).bddAbove
  obtain ⟨r,hr,hk,ok⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_gt_atTop K).and R.good_disk)).exists
  have safe (i) : line s (spin r i) ∈ F.good := by
    by_contra h
    have b := hK (mem_image_of_mem norm (show spin r i ∈ (line s ⁻¹' F.good)ᶜ from h))
    rw [norm_spin hr] at b
    exact hk.not_ge b
  have h : line s (r:ℂ) ∈ F.good := by simpa using safe 0
  let b : F.good := ⟨_,h⟩
  let q : Path b b := {
    toFun i := ⟨_,safe i⟩
    continuous_toFun := by unfold spin; fun_prop
    source' := Subtype.ext (congrArg (line s) spin_zero)
    target' := Subtype.ext (congrArg (line s) spin_one)
  }
  obtain ⟨t,e⟩ := R.turn hr ok h
  refine ⟨b,q,fun _ => ⟨rfl,trivial⟩,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := toKernel_surj F b x
  have l := t.pull q (fun _ => rfl) y
  rw [e] at l
  rw [action_toKernel,← neg_eq_iff_eq_neg,← hd.neg]
  exact congrArg (toKernel F b) l

theorem dual_detect (R : Rescale D G s) (hd : D.Ambient) (φ : Dual ℚ (kernel F c))
    (fixed : ∀ z ∈ N, ∀ ε, ∀ m : Meridian F.good (line s (F.pr s z)) ε,
      ∀ g : πpath m.base c, ∀ x, φ (action g (action m.loop x)) = φ (action g x)) : φ = 0 := by
  obtain ⟨b,q,hq,e⟩ := p.large_neg R hd
  let g : πpath b c := .mk (p.joined.joined b c).some
  obtain ⟨L,f,i⟩ := p.reads_all φ fixed b (q.source ▸ hq 0) g
  ext x
  obtain ⟨y,rfl⟩ := (action (F := F) g).surjective x
  have h := f q hq y
  rw [e,i,i,map_neg,map_neg] at h
  change φ (action g y) = 0
  linarith

end PencilH1
end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.PencilH1.dual_detect
