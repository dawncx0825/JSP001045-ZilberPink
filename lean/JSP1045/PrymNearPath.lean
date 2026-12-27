import JSP1045.PrymNearUnique

/-! Path naturality with unrelated charts at both endpoints. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M
open scoped unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space X] [T2Space Y] [T2Space Z]
    {p : C(X,ℂ)} {q : C(Y,ℂ)} {r : C(Z,ℂ)} {b : C(Z,I)}
    {d : C(X,X)} {d' : C(Y,Y)} {D N : Set X} {E M : Set Y}
    {C : Corners p d D N} {K : Corners q d' E M}
    {V W U : Set ℂ} {f : C(C.A,Z)} {g : C(K.A,Z)} {i : I}

lemma Motion.subset (h : Motion r b U) (m : V ⊆ U) (cl : IsClosed V) : Motion r b V :=
  ⟨h.compact.of_isClosed_subset (cl.preimage r.continuous) (preimage_mono m),
    fun z hz => h.move z (m hz)⟩

namespace Corners

theorem rel_path (hp : Nodal p N) (hq : Nodal q M)
    (v : V ∈ 𝓝 (0 : ℂ)) (w : W ∈ 𝓝 (0 : ℂ))
    (h : Motion r b U) (hu : U ∈ 𝓝 (0 : ℂ)) (s : AtEnd C.clock r b i f)
    (u : ∀ y, r (g y) = K.clock y) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (A : C.Comparison V ε) (B : K.Comparison W ε)
      a a' x x', Across s.over u (C.cut ε a) (K.cut ε a') →
      Across s.over u (C.centralCut x) (K.centralCut x') → A.Rel a x → B.Rel a' x' := by
  obtain ⟨U₁,h₁,t₁⟩ := (C.nodal hp).admits
  obtain ⟨U₂,h₂,t₂⟩ := (K.nodal hq).admits
  obtain ⟨T,z,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (inter_mem v w) (inter_mem hu (inter_mem h₁ h₂)))
  filter_upwards [t₁ T (fun _ a => (sub a).2.2.1) z cl,t₂ T (fun _ a => (sub a).2.2.2) z cl]
    with ε s₁ s₂
  obtain ⟨_,b₁⟩ := s₁
  obtain ⟨_,b₂⟩ := s₂
  intro A B a a' x x' near center first
  have hc := A.cutSpec.shrink b₁ (fun _ a => (sub a).1.1)
  have hk := B.cutSpec.shrink b₂ (fun _ a => (sub a).1.2)
  obtain ⟨l,hl,hl'⟩ := near
  obtain ⟨j,hj,hj'⟩ := center
  have eq : A.R (along f s.over 0 j) = along f s.over ε l := by
    rw [hj,hl]
    exact first
  have m := hc.slide hk (h.subset (fun _ a => (sub a).2.1) cl) cl s u j l eq
  rw [hj',hl'] at m
  exact m

theorem intrinsic_path (hp : Nodal p N) (hq : Nodal q M)
    (hd : Involutive d) (e : ∀ x, p (d x) = p x) (sw : ∀ x ∈ N, SwapChart p d x)
    (hd' : Involutive d') (e' : ∀ x, q (d' x) = q x) (sw' : ∀ x ∈ M, SwapChart q d' x)
    (h : Motion r b U) (hu : U ∈ 𝓝 (0 : ℂ)) (s : AtEnd C.clock r b i f)
    (u : ∀ y, r (g y) = K.clock y) (L : Corners p d D N) (R : Corners q d' E M)
    (v : V ∈ 𝓝 (0 : ℂ)) (w : W ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (A : L.Comparison V ε) (B : R.Comparison W ε)
      a a' x x', Across s.over u (C.cut ε a) (K.cut ε a') →
      Across s.over u (C.centralCut x) (K.centralCut x') → A.Rel a x → B.Rel a' x' := by
  obtain ⟨V',v',l⟩ := C.comparison hp hd sw
  obtain ⟨W',w',k⟩ := K.comparison hq hd' sw'
  filter_upwards [l,k,L.eventual_rel C hp hd e v v',K.eventual_rel R hq hd' e' w' w,
    rel_path hp hq v' w' h hu s u] with ε c k' m n path
  obtain ⟨A'⟩ := c
  obtain ⟨B'⟩ := k'
  intro A B a a' x x' near center first
  exact n B' B _ _ (path A' B' _ _ _ _ near center (m A A' _ _ first))

end Corners
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.intrinsic_path
