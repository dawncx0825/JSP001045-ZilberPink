import JSP1045.PrymNearComparison

/-! The rational subquotient map and its compatibility with the deck
involution, the central specialization, and variation. -/
noncomputable section
namespace JSP1045.Prym.Near.Corners.Comparison
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] [T2Space X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} {ε : ℝ} {V : Set ℂ} {C : Corners p d D N}
    (L : C.Comparison V ε) (hd : Involutive d) (e : ∀ x, p (d x) = p x)

include hd e in
private theorem exists_rho : ∃ f : L.Q →ₗ[ℚ] partH p D, ∀ y : L.Q,
    L.embed (f y) = C.cut ε y.val := by
  obtain ⟨g,hg⟩ := L.embed.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (L.embed_inj hd e))
  refine ⟨g.comp ((C.cut ε).comp L.Q.subtype),fun y => ?_⟩
  obtain ⟨v,hv⟩ := (L.mem _).mp y.prop
  have id : g (L.embed v) = v := DFunLike.congr_fun hg v
  change L.embed (g (C.cut ε y.val)) = _
  rw [← hv,id]

def rho (hd : Involutive d) (e : ∀ x, p (d x) = p x) : L.Q →ₗ[ℚ] partH p D :=
  (L.exists_rho hd e).choose

lemma rho_eq (x : L.Q) : L.embed (L.rho hd e x) = C.cut ε x.val :=
  (L.exists_rho hd e).choose_spec x

lemma rho_iff (x : L.Q) (z : partH p D) :
    L.rho hd e x = z ↔ L.embed z = C.cut ε x.val := by
  rw [← (L.embed_inj hd e).eq_iff,L.rho_eq hd e,eq_comm]

lemma rho_unique (f : L.Q →ₗ[ℚ] partH p D)
    (h : ∀ x : L.Q, L.embed (f x) = C.cut ε x.val) : L.rho hd e = f :=
  LinearMap.ext fun x => (L.rho_iff hd e x _).mpr (h x)

lemma rho_source (x : H p 0) : L.rho hd e ⟨L.S x,L.source_mem x⟩ = puncture p D x :=
  (L.rho_iff hd e _ _).mpr (L.embed_puncture x)

lemma rho_deck (x : L.Q) :
    L.rho hd e ⟨along d e ε x.val,L.deck_mem hd e _ x.prop⟩ =
      C.tau hd e (L.rho hd e x) := by
  rw [L.rho_iff hd e,L.embed_comm hd e,L.rho_eq hd e]
  exact (C.comm_cut hd e _).symm

lemma rho_anti (x : L.Q) (hx : along d e ε x.val = -x.val) :
    C.tau hd e (L.rho hd e x) = -L.rho hd e x := by
  rw [← L.rho_deck hd e,← map_neg]
  exact congrArg _ (Subtype.ext hx)

lemma rho_kills (x : L.Q) :
    L.rho hd e ⟨L.delta x.val,L.delta_mem _⟩ = 0 := by
  rw [L.rho_iff hd e,map_zero]
  change 0 = C.cut ε (L.T x.val - x.val)
  rw [map_sub,← L.commute,← L.rho_eq hd e x,L.embed_fixed,sub_self]

lemma rho_surj (z : partH p D) (hz : C.tau hd e z = -z) :
    ∃ x : L.Q, along d e ε x.val = -x.val ∧ L.rho hd e x = z := by
  have h : C.deckMap hd e ε (L.embed z) = -L.embed z := by
    rw [← L.embed_comm hd e,hz,map_neg]
  obtain ⟨y,hy,eq⟩ := C.onto hd e L.ne L.small (L.embed z) h
  exact ⟨⟨y,⟨z,eq.symm⟩⟩,hy,(L.rho_iff hd e _ _).mpr eq.symm⟩

end JSP1045.Prym.Near.Corners.Comparison
#print axioms JSP1045.Prym.Near.Corners.Comparison.rho_source
#print axioms JSP1045.Prym.Near.Corners.Comparison.rho_deck
#print axioms JSP1045.Prym.Near.Corners.Comparison.rho_kills
#print axioms JSP1045.Prym.Near.Corners.Comparison.rho_surj
