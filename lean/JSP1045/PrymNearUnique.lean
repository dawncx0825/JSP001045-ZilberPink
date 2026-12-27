import JSP1045.PrymNearRestrict

/-! The graph on nearby fibers is intrinsic as a germ. Neither the choice
of neighborhoods of the nodes nor the size of the tube enters the result. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} {C K : Corners p d D N} {V W : Set ℂ} {ε : ℝ}

lemma Specializes.shrink {s b : H p 0 →ₗ[ℚ] H p ε}
    (hs : Specializes p V ε s) (hb : Specializes p W ε b) (m : W ⊆ V) :
    Specializes p W ε s := by
  have eq : s = b := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := hs.all x
    let i := Support.inc (show tube p W ⊆ tube p V from preimage_mono m)
    have k {z} (hz : z ∈ W) : restrict p W hz (pullH ℚ i 1 y) = restrict p V (m hz) y := by
      unfold restrict
      rw [← pullH_comp_apply]
      rfl
    rw [hs.factor,← k hb.zero,hb.factor,k hb.mem]
  exact eq.symm ▸ hb

namespace Corners

lemma transfer (m : C.A ⊆ K.A)
    {s : H C.clock 0 →ₗ[ℚ] H C.clock ε} {b : H K.clock 0 →ₗ[ℚ] H K.clock ε}
    (hs : Specializes C.clock V ε s) (hb : Specializes K.clock V ε b)
    (a : H p ε) (x : partH p D) :
    along (p := C.clock) (q := K.clock) (Support.inc m) (fun _ => rfl) ε
      (b (K.centralCut x) - K.cut ε a) = s (C.centralCut x) - C.cut ε a := by
  let g := Support.inc m
  have u (w) : K.clock (g w) = C.clock w := rfl
  have k : C.centralCut x = along g u 0 (K.centralCut x) := by
    unfold centralCut along
    rw [← pullH_comp_apply]
    rfl
  rw [map_sub,k,hs.natural hb g u]
  congr 1
  unfold cut along
  rw [← pullH_comp_apply]
  rfl

variable [T2Space X]

lemma eventual_rel (C K : Corners p d D N) (h : Nodal p N)
    (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    (v : V ∈ 𝓝 (0 : ℂ)) (w : W ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (A : C.Comparison V ε) (B : K.Comparison W ε),
      ∀ a x, A.Rel a x → B.Rel a x := by
  obtain ⟨L,r,m⟩ := C.common K
  obtain ⟨U₁,h₁,t₁⟩ := (C.nodal h).admits
  obtain ⟨U₂,h₂,t₂⟩ := (K.nodal h).admits
  obtain ⟨U₃,h₃,t₃⟩ := (L.nodal h).admits
  obtain ⟨Z,z,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (inter_mem v w) (inter_mem h₁ (inter_mem h₂ h₃)))
  have := L.fin.to_subtype
  have sm : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ε < (L.c i).a^2 :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (pow_pos (L.c i).positive 2))
  filter_upwards [t₁ Z (fun _ a => (sub a).2.1) z cl,t₂ Z (fun _ a => (sub a).2.2.1) z cl,
    t₃ Z (fun _ a => (sub a).2.2.2) z cl,self_mem_nhdsWithin,sm] with ε s₁ s₂ s₃ he l
  obtain ⟨_,b₁⟩ := s₁
  obtain ⟨_,b₂⟩ := s₂
  obtain ⟨b,hb⟩ := s₃
  have small (i) : ‖(ε : ℂ)‖ < (L.c i).a^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < ε from he)]
    exact l i
  intro A B a x rel
  have hc := A.cutSpec.shrink b₁ (fun _ a => (sub a).1.1)
  have hk := B.cutSpec.shrink b₂ (fun _ a => (sub a).1.2)
  have q : b (L.centralCut x) - L.cut ε a = 0 := by
    apply r.injective small hd e
    rw [map_zero,transfer r.smaller hc hb]
    exact sub_eq_zero.mpr rel
  apply sub_eq_zero.mp
  change B.R (K.centralCut x) - _ = 0
  rw [← transfer m hk hb,q,map_zero]

theorem intrinsic (C K : Corners p d D N) (h : Nodal p N)
    (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    (v : V ∈ 𝓝 (0 : ℂ)) (w : W ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (A : C.Comparison V ε) (B : K.Comparison W ε),
      A.Q = B.Q ∧ ∀ a x, A.Rel a x ↔ B.Rel a x := by
  filter_upwards [C.eventual_rel K h hd e v w,K.eventual_rel C h hd e w v] with ε f g
  intro A B
  refine ⟨?_,fun a x => ⟨f A B a x,g B A a x⟩⟩
  ext a
  rw [A.mem,B.mem]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,f A B a x hx⟩,fun ⟨x,hx⟩ => ⟨x,g B A a x hx⟩⟩

end Corners
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.intrinsic
