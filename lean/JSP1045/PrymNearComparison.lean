import JSP1045.PrymNearMaps

/-! The rational degree-one comparison on a nearby fiber.
The full central specialization and the specialization on the cut are
computed on one common tube. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} {ε : ℝ} {V : Set ℂ}

namespace Corners

structure Comparison (C : Corners p d D N) (V : Set ℂ) (ε : ℝ) where
  T : H p ε →ₗ[ℚ] H p ε
  U : H C.clock ε →ₗ[ℚ] H C.clock ε
  S : H p 0 →ₗ[ℚ] H p ε
  R : H C.clock 0 →ₗ[ℚ] H C.clock ε
  tr : Transport p ε T
  cutTr : Transport C.clock ε U
  spec : Specializes p V ε S
  cutSpec : Specializes C.clock V ε R
  ne : (ε : ℂ) ≠ 0
  small : ∀ i, ‖(ε:ℂ)‖ < (C.c i).a^2

variable (C : Corners p d D N) (hd : Involutive d) (e : ∀ x, p (d x) = p x)

theorem comparison [T2Space X] (h : Nodal p N) (hd : Involutive d)
    (sw : ∀ x ∈ N, SwapChart p d x) :
    ∃ V ∈ 𝓝 (0 : ℂ), ∀ᶠ ε : ℝ in 𝓝[>] 0, Nonempty (C.Comparison V ε) := by
  have := C.fin.to_subtype
  have hc := C.nodal h
  obtain ⟨D₁,h₁,a⟩ := h.admits
  obtain ⟨D₂,h₂,b⟩ := hc.admits
  obtain ⟨V,v,cl,s⟩ := exists_mem_nhds_isClosed_subset (inter_mem h₁ h₂)
  refine ⟨V,v,?_⟩
  have sm : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ε < (C.c i).a^2 :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (pow_pos (C.c i).positive 2))
  filter_upwards [a V (s.trans inter_subset_left) v cl,
    b V (s.trans inter_subset_right) v cl,h.transport sw,hc.transport (C.retained hd sw),
    self_mem_nhdsWithin,sm] with ε r u t w he l
  have ep : 0 < ε := he
  obtain ⟨T,hT⟩ := t
  obtain ⟨U,hU⟩ := w
  obtain ⟨S,hS⟩ := r
  obtain ⟨R,hR⟩ := u
  refine ⟨⟨T,U,S,R,hT,hU,hS,hR,by exact_mod_cast ep.ne',fun i => ?_⟩⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ep]
  exact l i

namespace Comparison

variable {C} (L : C.Comparison V ε)

def embed : partH p D →ₗ[ℚ] H C.clock ε := L.R.comp C.centralCut

lemma embed_inj [T2Space X] (hd : Involutive d) (e : ∀ x, p (d x) = p x) :
    Injective L.embed := L.cutSpec.inj.comp (C.cut_injective hd e)

lemma embed_comm (hd : Involutive d) (e : ∀ x, p (d x) = p x) (x : partH p D) :
    L.embed (C.tau hd e x) = C.deckMap hd e ε (L.embed x) := by
  rw [embed,LinearMap.comp_apply,C.comm_central hd e]
  exact L.cutSpec.natural L.cutSpec _ (C.deck_over hd e) _

lemma embed_puncture (x : H p 0) : L.embed (puncture p D x) = C.cut ε (L.S x) := by
  rw [embed,LinearMap.comp_apply,C.cut_zero]
  exact L.cutSpec.natural L.spec (subVal C.A) (fun _ => rfl) x

lemma embed_fixed (x : partH p D) : L.U (L.embed x) = L.embed x :=
  (L.cutTr _ _).mp (L.cutSpec.fixed _)

lemma commute (x : H p ε) : L.U (C.cut ε x) = C.cut ε (L.T x) :=
  L.cutTr.natural L.tr (subVal C.A) (fun _ => rfl) x

abbrev delta := L.T - LinearMap.id

lemma im_delta (x : H p ε) : L.delta x ∈ LinearMap.range L.S :=
  L.spec.difference _ _ ((L.tr x (L.T x)).mpr rfl)

lemma kills (x : H p 0) : L.delta (L.S x) = 0 :=
  sub_eq_zero.mpr ((L.tr _ _).mp (L.spec.fixed x))

lemma nil (x : H p ε) : L.delta (L.delta x) = 0 := by
  obtain ⟨z,hz⟩ := L.im_delta x
  exact (congrArg L.delta hz.symm).trans (L.kills z)

def Q : Submodule ℚ (H p ε) := L.embed.range.comap (C.cut ε)
lemma mem (x : H p ε) : x ∈ L.Q ↔ ∃ z, L.embed z = C.cut ε x := Iff.rfl

lemma source_mem (x : H p 0) : L.S x ∈ L.Q := ⟨_,L.embed_puncture x⟩
lemma delta_mem (x : H p ε) : L.delta x ∈ L.Q := by
  obtain ⟨v,e⟩ := L.im_delta x
  exact e ▸ L.source_mem v

lemma deck_mem (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    (x : H p ε) (h : x ∈ L.Q) : along d e ε x ∈ L.Q := by
  obtain ⟨z,hz⟩ := (L.mem _).mp h
  exact ⟨_,(L.embed_comm hd e z).trans
    ((congrArg (C.deckMap hd e ε) hz).trans (C.comm_cut hd e x).symm)⟩

end Comparison
end Corners
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.comparison
#print axioms JSP1045.Prym.Near.Corners.Comparison.delta_mem
#print axioms JSP1045.Prym.Near.Corners.Comparison.deck_mem
