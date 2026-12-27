import JSP1045.PrymNearOutside
import JSP1045.PrymNearSpec
import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoVanPacket

/-! Small nonzero circles are in the movable locus uniformly over
the fiber. Their cohomological transport is an isomorphism and is
natural with respect to maps of families, in particular the deck map. -/
noncomputable section
set_option maxHeartbeats 120000
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M Milnor
open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : C(X,ℂ)} {q : C(Y,ℂ)}
    {N : Set X} {d : C(X,X)} {ε : ℝ} {T : H p ε →ₗ[ℚ] H p ε} {U : H q ε →ₗ[ℚ] H q ε}

lemma Track.precompose {x y : H q ε} (h : Track q ε x y)
    (f : C(X,Y)) (e : ∀ x, q (f x) = p x) :
    Track p ε (along f e ε x) (along f e ε y) := by
  obtain ⟨w,rfl,rfl⟩ := h
  let k : C(probe p ε,probe q ε) :=
    ⟨fun z => ⟨(f z.val.1,z.val.2),(e _).trans z.prop⟩,by fun_prop⟩
  refine ⟨pullH ℚ k 1 w,?_,?_⟩ <;> unfold along <;>
    rw [← pullH_comp_apply,← pullH_comp_apply] <;> rfl

lemma Transport.natural (ht : Transport p ε T) (hu : Transport q ε U)
    (f : C(X,Y)) (e : ∀ x, q (f x) = p x) (x : H q ε) :
    T (along f e ε x) = along f e ε (U x) :=
  (ht _ _).mp (((hu x (U x)).mpr rfl).precompose f e)

lemma Transport.commute (ht : Transport p ε T) (d : C(X,X)) (hd : ∀ x, p (d x) = p x)
    (x : H p ε) : T (along d hd ε x) = along d hd ε (T x) :=
  ht.natural ht d hd x

lemma SwapChart.moves {x : X} (h : SwapChart p d x) :
    ∀ᶠ y in 𝓝 x, p y ≠ 0 → CanMove p ∅ y := by
  obtain ⟨e,he,_,eq⟩ := h
  filter_upwards [e.open_source.eventually_mem he] with y hy hn
  have nn : (e y).1 ≠ 0 := fun hz => hn (by rw [(eq y hy).1,hz,zero_mul])
  apply CanMove.of_chart e hy (move_left nn 0).empty
  filter_upwards [e.open_source.eventually_mem hy] with z hz
  exact ⟨(eq z hz).1.symm,Iff.rfl⟩

lemma Nodal.movable (h : Nodal p N) (sw : ∀ x ∈ N, SwapChart p d x) :
    ∃ D ∈ 𝓝 (0 : ℂ), ∀ x, p x ∈ D → p x ≠ 0 → CanMove p ∅ x := by
  let V := interior {x | p x ≠ 0 → CanMove p ∅ x}
  have m (x : X) (hx : p x = 0) : x ∈ V := by
    apply mem_interior_iff_mem_nhds.mpr
    by_cases n : x ∈ N
    · exact (sw x n).moves
    filter_upwards [(h.move _ hx n).eventually p.continuous.continuousAt] with _ e _ using e
  refine ⟨(p '' Vᶜ)ᶜ,(h.proper.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds ?_,
    fun x e => show p x ≠ 0 → CanMove p ∅ x from interior_subset (show x ∈ V from
      Classical.byContradiction fun n => e ⟨x,n,rfl⟩)⟩
  rintro ⟨x,hx,e⟩
  exact hx (m _ e)

variable [T2Space X]

lemma Nodal.spin_bijective (h : Nodal p N) (sw : ∀ x ∈ N, SwapChart p d x) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Bijective (pullH ℚ (start p ε) 1) ∧ Bijective (pullH ℚ (finish p ε) 1) := by
  obtain ⟨D,hD,move⟩ := h.movable sw
  let F : VanPacket X ℂ :=
    ⟨p,D \ {0},∅,h.proper,inferInstance,inferInstance,fun x m => move x m.1 m.2⟩
  filter_upwards [self_mem_nhdsWithin,small_spin hD] with ε he spinD
  have mem (t : I) : spin ε t ∈ F.good :=
    ⟨spinD.2 _,norm_pos_iff.mp (by rw [norm_spin he]; exact he)⟩
  let g : C(I,F.good) := ⟨fun t => ⟨_,mem t⟩,by fun_prop⟩
  let a : F.good := ⟨ε,by simpa using mem 0⟩
  have start_eq : g 0 = a := Subtype.ext spin_zero
  have end_eq : g 1 = a := Subtype.ext spin_one
  exact ⟨F.bijective_atFiber ℚ 1 g 0 (.interval _) start_eq,
    F.bijective_atFiber ℚ 1 g 1 (.interval _) end_eq⟩

theorem Nodal.transport_iso (h : Nodal p N) (sw : ∀ x ∈ N, SwapChart p d x) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ e : H p ε ≃ₗ[ℚ] H p ε, Transport p ε e.toLinearMap := by
  filter_upwards [h.spin_bijective sw] with ε hε
  let a := LinearEquiv.ofBijective _ hε.1
  let b := LinearEquiv.ofBijective _ hε.2
  refine ⟨a.symm.trans b,fun x y => ?_⟩
  change Track p ε x y ↔ b (a.symm x) = y
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact congrArg b (a.symm_apply_apply w)
  · intro eq
    exact ⟨a.symm x,a.apply_symm_apply x,eq⟩

theorem Nodal.transport (h : Nodal p N) (sw : ∀ x ∈ N, SwapChart p d x) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ T, Transport p ε T := by
  filter_upwards [h.transport_iso sw] with ε hε
  obtain ⟨e,he⟩ := hε
  exact ⟨e.toLinearMap,he⟩

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Nodal.transport
#print axioms JSP1045.Prym.Near.Transport.commute
