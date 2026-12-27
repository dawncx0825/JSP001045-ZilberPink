import JSP1045.PrymFilRetain
import JSP1045.PrymFilJoin
import JSP1045.PrymGraphRank
import JSP1045.PrymGraphCount
import JSP1045.PrymFilBound
import JSP1045.PrymNeckDivRows
import JSP1045.PrymFilCircleRows
import JSP1045.PrymFilPotential
import JSP1045.PrymFilSlow
import JSP1045.PrymDivGluePeriod
import JSP1045.PrymNearSheets
import JSP1045.PrymLoopCenter












/-! Vanishing after restriction means the representing function on
the compact nodes can be taken to vanish at every retained node. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 370000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Matrix Filter _root_.Topology Module
open OAI.NumberTheory.Transcendence Betti Cell
open Near Near.Corners Near.Corners.Comparison
variable {S : Scheme.{0}} {X Y : SFT S} {L : Y.X.Line} {a : Y.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (i : X ⟶ Y)
    (E : DoubleCover (i.hom.lineMap L) ((i.hom.rawMap a)^2))
    {j : total (X := X) E (ha.pull i.hom) ⟶ total (X := Y) D ha}
    (h : Over D ha i.hom E j.hom) (s : S.pt ℂ)
    {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {P N : Set M} {V : Set ℂ}
    (k : (total (X := Y) D ha).pt s ≃ₜ fiber p 0)
    (g : (total (X := X) E (ha.pull i.hom)).pt s ≃ₜ punct p P)
    (comm : ∀ v, (g v).val = (k (j.an s v)).val)
    (e : ∀ x, p (d x) = p x)
    (deck : ∀ z, k ((switch D ha).an s z) = onLevel (U := {(0:ℂ)}) d e (k z))

local notation "T" => (nodes (X := Y) D ha).pt s
local notation "U" => (nodes (X := X) E (ha.pull i.hom)).pt s
local notation "ι" => (glue D ha).an s
local notation "ι₀" => (glue E (ha.pull i.hom)).an s

variable [DiscreteTopology ((nodes (X := Y) D ha).pt s)]
    [PathConnectedSpace (X.pt s)] [PathConnectedSpace (Y.pt s)]

lemma as_label (z : (pair (glue D ha)).HB s ℚ 1) (hz : forgetB s ℚ 1 (glue D ha) z = 0) :
    ∃ χ : T → ℚ, nodeClass D ha s χ = z := by
  have hz' : πH ℚ ι 1 (pairB s ℚ 1 (glue D ha) z) = 0 := by
    unfold forgetB at hz
    rw [πH_pairB,hz,map_zero]
  obtain ⟨χ,hχ⟩ := PathShear.boundary_surjective (u := ι) (K := ℚ)
    ⟨_,LinearMap.mem_ker.mpr hz'⟩
  refine ⟨χ,?_⟩
  apply (pairB s ℚ 1 (glue D ha)).injective
  rw [nodeClass,LinearEquiv.apply_symm_apply]
  exact congrArg Subtype.val hχ

include h comm in
theorem deleted_label (z : (pair (glue D ha)).HB s ℚ 1)
    (hz : forgetB s ℚ 1 (glue D ha) z = 0)
    (zero : puncture p P (moved D ha s k z) = 0) :
    ∃ χ : T → ℚ, (∀ (u : T) (v : U), ι u = i.an s (ι₀ v) → χ u = 0) ∧
      nodeClass D ha s χ = z := by
  obtain ⟨w,rfl⟩ := as_label D ha s z hz
  by_cases ex : ∃ (u : T) (v : U), ι u = i.an s (ι₀ v)
  · obtain ⟨x,y,hx⟩ := ex
    have := (excision D ha).closed
    have : IsClosedImmersion (node D ha) :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion)
        (square D ha) inferInstance
    have inj : Function.Injective ι := fun _ _ m => Subtype.ext
      ((node D ha).pt_injective (congrArg Subtype.val m))
    refine ⟨fun t => w t - w x,?_,?_⟩
    · intro u v hu
      apply sub_eq_zero.mpr
      by_contra ne
      have sep (a b : T) (f : ι a = i.an s (ι₀ y)) (e : ι b = i.an s (ι₀ v)) : w b ≠ w a := by
        rw [inj (e.trans hu.symm),inj (f.trans hx.symm)]
        exact ne
      obtain ⟨_,_,l,_,nl,ll⟩ := retained_node D ha i E (j := j) h s
        (x := y) (y := v) w sep (PathConnectedSpace.somePath _ _)
      have eq := puncture_into D ha i E (j := j) s k g comm _ l ll
      have eq' : moved E (ha.pull i.hom) s g l = 0 := eq.symm.trans zero
      apply nl
      apply (into_spec E (ha.pull i.hom) s).1
      apply (pullH_bijective ℚ (fromView g) g.symm.isHomeomorph 1).1
      rw [map_zero,map_zero]
      exact eq'
    · have q : PathShear.boundary ℚ ι (fun t => w t - w x) = PathShear.boundary ℚ ι w := by
        rw [← sub_eq_zero,← map_sub,PathShear.boundary_kernel]
        intro y z
        simp only [Pi.sub_apply]
        ring
      unfold nodeClass
      rw [q]
  exact ⟨w,fun a b e => (ex ⟨a,b,e⟩).elim,rfl⟩

include h comm deck in
theorem deleted_preimage [Smooth Y.π] (dim : ∀ x, Y.π.rdim x = 1)
    (nod : Nodal p N) (iv : Involutive d) (sw : ∀ x ∈ N, SwapChart p d x)
    (two : TwoComponents p) (hv : V ∈ 𝓝 (0:ℂ)) (C : Corners p d P N) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (B : C.Comparison V ε) (u : minusSpace d e ε),
      B.Rel u.val 0 →
      ∃ χ : T → ℚ, (∀ (x : T) (y : U), ι x = i.an s (ι₀ y) → χ x = 0) ∧
        specializeMinus D ha s k e deck B (nodeClass D ha s χ) = u := by
  filter_upwards [graph_bounds D ha s k e deck dim nod iv sw two hv C] with ε ok
  intro B u hu
  obtain ⟨m,eq⟩ := (B.rel_iff iv e _ _).mp hu
  obtain ⟨z,hz,hz'⟩ := (ok B).2.2.2.2 ⟨u,m⟩ eq
  have zero : puncture p P (moved D ha s k z) = 0 := by
    apply B.embed_inj iv e
    rw [B.embed_puncture]
    have hh : B.S (moved D ha s k z) = u.val := congrArg Subtype.val hz'
    rw [hh]
    exact Eq.symm hu
  obtain ⟨χ,r,rfl⟩ := deleted_label D ha i E (j := j) h s k g comm z hz zero
  exact ⟨χ,r,hz'⟩

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.deleted_preimage
end



/-! Passage from scalar limits to the complex equations of the graph. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Graph
open Matrix Function Filter _root_.Topology Set
local notation "η" => algebraMap ℚ ℂ
local notation "𝓕" => 𝓝[>] (0:ℝ)

variable {n l α : Type} [Fintype n] [Fintype l] [DecidableEq n]

structure ResultAt (P : Matrix n n ℚ) (f : ℝ → n → ℂ) (x : n → ℂ) : Prop where
  tend : Tendsto (fun ε => f ε + Bank.radial (ε^2) • (P.map η *ᵥ f ε)) 𝓕 (𝓝 x)
  mer : ∀ i, ∃ h : ℂ → ℂ, MeromorphicAt h 0 ∧ ∀ᶠ ε : ℝ in 𝓕,
    (P.map η *ᵥ f ε) i = h ((ε:ℂ)^2)

structure RowData (P : Matrix n n ℚ) (G : (n → ℚ) → (l → ℚ) → Prop)
    (fixed : (l → ℚ) → Prop) (f : α → ℝ → n → ℂ) (w : α → l → ℂ)
    (unit : ℝ → n → ℂ) : Prop where
  slow : ∀ u i, Neck.Slow (fun ε => f u ε i)
  unit_slow : ∀ i, Neck.Slow (fun ε => unit ε i)
  point : ∀ z, ResultAt P unit z →
    ∃ (x : n → ℚ) (y : l → ℚ), z = η ∘ x ∧ x ≠ 0 ∧ P *ᵥ x = 0 ∧
      x ∈ P.mulVecLin.range ∧ G x y ∧ y ≠ 0 ∧ fixed y
  open_read : ∀ {k : Type} [Fintype k] (i : Matrix n k ℚ) (j : Matrix l k ℚ),
    Function.Injective i.mulVec → (∀ v w, G v w ↔ ∃ t, i *ᵥ t = v ∧ j *ᵥ t = w) →
    ∀ u z, ResultAt P (f u) z → ∃ t, i.map η *ᵥ t = z ∧ j.map η *ᵥ t = w u
  deleted : ∀ z : α → n → ℂ, (∀ u, ResultAt P (f u) (z u)) →
    ∀ x, G x 0 → η ∘ x ∈ Submodule.span ℂ (range z)

theorem ResultAt.read {P : Matrix n n ℚ} {f : ℝ → n → ℂ} {z : n → ℂ}
    (h : ResultAt P f z) (sq : P * P = 0)
    {ι κ : Type*} (u : ι → n → ℚ) (v : κ → n → ℚ) (w : κ → l → ℚ) (y : l → ℂ)
    (rings : ∀ i, Tendsto (fun ε => (η ∘ u i) ⬝ᵥ f ε) 𝓕 (𝓝 0))
    (tests : ∀ i, Tendsto (fun ε => (η ∘ v i) ⬝ᵥ f ε) 𝓕 (𝓝 ((η ∘ w i) ⬝ᵥ y)))
    {k : Type} [Fintype k] (i : Matrix n k ℚ) (j : Matrix l k ℚ)
    (inj : Function.Injective i.mulVec)
    (aim : ∀ a b, (∀ r, u r ⬝ᵥ a = 0) → (∀ r, v r ⬝ᵥ a = w r ⬝ᵥ b) →
      ∃ t, i *ᵥ t = a ∧ j *ᵥ t = b) :
    ∃ t, i.map η *ᵥ t = z ∧ j.map η *ᵥ t = y := by
  have sq' : P.map η * P.map η = 0 := by rw [← Matrix.map_mul,sq,Matrix.map_zero _ (map_zero _)]
  exact complex_tests i j inj z y u v w aim
    (fun i => (row_limit _ _ _ _ _ sq' (rings i) h.tend h.mer squared_time).1)
    (fun i => (row_limit _ _ _ _ _ sq' (tests i) h.tend h.mer squared_time).1)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.ResultAt.read
end



/-! Nodal classes in the kernel of restriction are generated by columns
whose limiting periods separate the deleted nodes. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 520000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Matrix Filter _root_.Topology Module
open OAI.NumberTheory.Transcendence Betti Cell
open Near Near.Corners Near.Corners.Comparison
local notation "η" => algebraMap ℚ ℂ
local notation "𝓕" => 𝓝[>] (0:ℝ)

lemma read_span {n α I T : Type} [Fintype n] [DecidableEq n] (P : Matrix n n ℚ)
    (x y : I → T) (l : I → n → ℚ) (R : α → n → ℂ) (β : α → T → ℂ)
    (read : ∀ i j, (η ∘ l i) ⬝ᵥ R j = 4 * (β j (y i) - β j (x i)))
    (nil : ∀ i j, (η ∘ l i) ⬝ᵥ (P.map η *ᵥ R j) = 0)
    (χ : T → ℚ) (gen : η ∘ χ ∈ Submodule.span ℂ (range β)) :
    ∃ v ∈ Submodule.span ℂ (range R), ∀ i,
      (η ∘ l i) ⬝ᵥ v = η (2 * (χ (y i) - χ (x i))) ∧
      (η ∘ l i) ⬝ᵥ (P.map η *ᵥ v) = 0 := by
  have step (z : T → ℂ) (hz : z ∈ Submodule.span ℂ (range β)) :
      ∃ v ∈ Submodule.span ℂ (range R), ∀ i, (η ∘ l i) ⬝ᵥ v = 4 * (z (y i) - z (x i)) ∧
        (η ∘ l i) ⬝ᵥ (P.map η *ᵥ v) = 0 := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      exact ⟨R j,Submodule.subset_span (mem_range_self _),fun i => ⟨read i j,nil i j⟩⟩
    | zero => exact ⟨0,Submodule.zero_mem _,fun _ => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨u,hu,q⟩ := ha
      obtain ⟨v,hv,r⟩ := hb
      refine ⟨u+v,Submodule.add_mem _ hu hv,fun i => ?_⟩
      rw [mulVec_add,dotProduct_add,dotProduct_add,(q i).1,(q i).2,(r i).1,(r i).2,add_zero,
        Pi.add_apply,Pi.add_apply]
      exact ⟨by ring,rfl⟩
    | smul c a _ ha =>
      obtain ⟨u,hu,q⟩ := ha
      refine ⟨c • u,Submodule.smul_mem _ _ hu,fun i => ?_⟩
      rw [mulVec_smul,dotProduct_smul,dotProduct_smul,(q i).1,(q i).2,smul_zero,Pi.smul_apply,
        Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul]
      exact ⟨by ring,rfl⟩
  obtain ⟨v,hv,e⟩ := step _ (Submodule.smul_mem _ ((2:ℂ)⁻¹) gen)
  refine ⟨v,hv,fun i => ⟨(e i).1.trans ?_,(e i).2⟩⟩
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,map_mul,map_sub,map_ofNat]
  ring

variable {S : Scheme.{0}} {X Y : SFT S} {L : Y.X.Line} {a : Y.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (i : X ⟶ Y)
    (E : DoubleCover (i.hom.lineMap L) ((i.hom.rawMap a)^2))
    {j : total (X := X) E (ha.pull i.hom) ⟶ total (X := Y) D ha}
    (h : Over D ha i.hom E j.hom) (s : S.pt ℂ)
    {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {P N : Set M} {V : Set ℂ}
    (k : (total (X := Y) D ha).pt s ≃ₜ fiber p 0)
    (g : (total (X := X) E (ha.pull i.hom)).pt s ≃ₜ punct p P)
    (comm : ∀ v, (g v).val = (k (j.an s v)).val)
    (e : ∀ x, p (d x) = p x)
    (deck : ∀ z, k ((switch D ha).an s z) = onLevel (U := {(0:ℂ)}) d e (k z))

local notation "T" => (nodes (X := Y) D ha).pt s
local notation "U" => (nodes (X := X) E (ha.pull i.hom)).pt s
local notation "ι" => (glue D ha).an s
local notation "ι₀" => (glue E (ha.pull i.hom)).an s
variable [DiscreteTopology ((nodes (X := Y) D ha).pt s)]
    [PathConnectedSpace (X.pt s)] [PathConnectedSpace (Y.pt s)]
    [Nonempty ((nodes (X := Y) D ha).pt s)]
    {n α : Type} [Fintype n] [DecidableEq n]

include h comm deck in
theorem deleted_span [Smooth Y.π] (dim : ∀ x, Y.π.rdim x = 1)
    (nod : Nodal p N) (iv : Involutive d) (sw : ∀ x ∈ N, SwapChart p d x)
    (two : TwoComponents p) (hv : V ∈ 𝓝 (0:ℂ)) (C : Corners p d P N)
    (A : Matrix n n ℚ) (nil : A * A = 0)
    (m : ∀ ε : ℝ, C.Comparison V (ε^2) →
      ((n → ℚ) ≃ₗ[ℚ] minusSpace d e (ε^2)) → Prop)
    (u : n → ℚ)
    (av : ∀ᶠ ε in 𝓕, ∃ J φ, m ε J φ ∧
      (∀ w, φ (A *ᵥ w) = J.logMinus e (φ w)) ∧ J.Rel (φ u).val 0)
    (R : α → n → ℂ) (β : α → T → ℂ)
    (gen : ∀ χ : T → ℚ, (∀ (x : T) (y : U), ι x = i.an s (ι₀ y) → χ x = 0) →
      η ∘ χ ∈ Submodule.span ℂ (range β))
    (test : ∀ r : TestIndex D ha s, ∃ (l : n → ℚ) (L : LiftedLoop p),
      L.Represents k (across D ha s r.2.2) ∧ Measured e C m l L ∧
      ∀ j, (η ∘ l) ⬝ᵥ R j = 4 * (β j r.2.1 - β j r.1) ∧
        (η ∘ l) ⬝ᵥ (A.map η *ᵥ R j) = 0) :
    η ∘ u ∈ Submodule.span ℂ (range R) := by
  have sq : Tendsto (fun ε : ℝ => ε^2) 𝓕 𝓕 :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.pow 2).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun x e => pow_pos (show 0 < x from e) 2⟩
  have ex := sq.eventually (nod.range_eq_ker sw two hv)
  have fd : FiniteDimensional ℚ ((pair (glue D ha)).HB s ℚ 1) := by
    obtain ⟨ε,e₁,J,φ,_⟩ := (ex.and av).exists
    have inj := (specialize_equiv D ha s k e deck J (e₁ J.S J.spec J.T J.tr)).1
    exact FiniteDimensional.of_injective
      (φ.symm.toLinearMap.comp (specializeMinus D ha s k e deck J)) (φ.symm.injective.comp inj)
  obtain ⟨rows,det⟩ := finite_tests (testForm D ha s) (detect D ha s)
  choose l L rep ms read using test
  have lift (r : TestIndex D ha s) : ∀ᶠ ε in 𝓕, ∀ J φ, m ε J φ →
      ∀ t, l r ⬝ᵥ φ.symm (specializeMinus D ha s k e deck J t) = testForm D ha s r t := by
    filter_upwards [test_lift D ha s k e deck hv C r (L r) (rep r),ms r] with ε b r₀
    obtain ⟨q,b⟩ := b
    intro J φ hm t
    rw [r₀ q J φ hm,φ.apply_symm_apply,b]
  have pick := sq.eventually (deleted_preimage D ha i E (j := j) h s k g comm e deck
    dim nod iv sw two hv C)
  obtain ⟨ε,⟨⟨ex₀,grab⟩,hr⟩,J,φ,hm,lg,zero⟩ := (((ex.and pick).and
    ((eventually_all_finite rows.finite_toSet).mpr (fun r _ => lift r))).and av).exists
  obtain ⟨χ,dχ,pre⟩ := grab J (φ u) zero
  obtain ⟨v,hv',val⟩ := read_span A (fun r : TestIndex D ha s => r.1) (fun r => r.2.1)
    l R β (fun r j => (read r j).1) (fun r j => (read r j).2) χ (gen χ dχ)
  let B := φ.symm.toLinearMap.comp (specializeMinus D ha s k e deck J)
  have im : A.mulVecLin.ker ≤ B.range := by
    intro w hw
    have mem : φ w ∈ (J.logMinus e).ker := by
      apply LinearMap.mem_ker.mpr
      rw [← lg,show A *ᵥ w = 0 from hw,map_zero]
    rw [← (specialize_equiv D ha s k e deck J (ex₀ J.S J.spec J.T J.tr)).2] at mem
    obtain ⟨t,ht⟩ := mem
    exact ⟨t,φ.symm_apply_eq.mpr ht⟩
  have kv : A.map η *ᵥ v = 0 := by
    have kv' : A.map η *ᵥ A.map η *ᵥ v = 0 := by
      rw [mulVec_mulVec,← Matrix.map_mul,nil,Matrix.map_zero _ (_root_.map_zero _),zero_mulVec]
    have t := read_limit _ rows det B A im 0 _ kv' (fun r e => ⟨l r,hr r e J φ hm,
      by rw [(val r).2,map_zero,map_zero]⟩)
    rw [t,map_zero]
    exact funext fun _ => map_zero _
  have fin := read_limit _ rows det B A im (nodeClass D ha s χ) v kv (fun r e =>
    ⟨l r,hr r e J φ hm,(val r).1.trans (congrArg η (node_value D ha s χ r.2.2).symm)⟩)
  change v = η ∘ φ.symm (specializeMinus D ha s k e deck J (nodeClass D ha s χ)) at fin
  rw [pre,φ.symm_apply_apply] at fin
  exact fin ▸ hv'

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.deleted_span
end








/-! Complex labels at the deleted nodes, without choosing rational numerical values. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cx Cell
local notation "η" => algebraMap ℚ ℂ
local notation "onec" X:arg => (cochain ℂ X).E 1

private lemma complex_shift {X : Type} [TopologicalSpace X] (z : onec X)
    (hz : (cochain ℂ X).Cycle z) (k : X → ℂ) :
    ∃ c : onec X, (cochain ℂ X).Cycle c ∧ (cochain ℂ X).cl c = (cochain ℂ X).cl z ∧
      ∀ {x y : X} (p : Path x y), pathEval p c = pathEval p z + (k y - k x) := by
  let b : (cochain ℂ X).E 0 := evalZero.symm k
  refine ⟨z + (cochain ℂ X).d (by decide) b,hz.add (cycle_d ..),?_,?_⟩
  · rw [cl_add hz (cycle_d ..),cl_d,add_zero]
  intro x y p
  rw [map_add,pathEval_d,show evalZero b = k from AddEquiv.apply_symm_apply _ _]

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
local notation "R" => (right (X := X) D ha).an s
local notation "L₀" => (left (X := X) D ha).an s
local notation "N" => (nodes (X := X) D ha).pt s
local notation "Y" => (total (X := X) D ha).pt s
local notation "g" => (glue (X := X) D ha).an s

variable [PathConnectedSpace (X.pt s)] [Nonempty ((nodes (X := X) D ha).pt s)]
    [DiscreteTopology ((nodes (X := X) D ha).pt s)] [Finite ((nodes (X := X) D ha).pt s)]
    (χ : (nodes (X := X) D ha).pt s → ℂ) (α β : X.pt s → ℂ)
    (hα : ∀ i : (nodes (X := X) D ha).pt s, α ((glue (X := X) D ha).an s i) = χ i)
    (hβ : ∀ i : (nodes (X := X) D ha).pt s, β ((glue (X := X) D ha).an s i) = χ i)

def nodeC : cohom ℂ Y 1 := by
  classical
  letI := Fintype.ofFinite N
  exact ∑ i : N, χ i • node_complex (X := X) D ha s (fun j => if j = i then 1 else 0)

lemma nodeC_value {i j : N} (p : Path (g i) (g j)) :
    loopValue (across (X := X) D ha s p) (nodeC (X := X) D ha s χ) = 2 * (χ j - χ i) := by
  classical
  letI := Fintype.ofFinite N
  rw [nodeC,map_sum]
  trans ∑ t : N, ((if j = t then 2 * χ t else 0) - (if i = t then 2 * χ t else 0))
  · apply Finset.sum_congr rfl
    intro t _
    rw [loopValue_smul,node_complex_value]
    by_cases hj : j = t <;> by_cases hi : i = t <;> simp [hi,hj] <;> ring
  · simp [Finset.sum_sub_distrib,mul_sub]

lemma nodeC_transfer {x y : Y} (p : Path x x) (q : Path y y)
    (eq : ∀ z : cohom ℚ Y 1, loopValue p z = loopValue q z) :
    loopValue p (nodeC (X := X) D ha s χ) = loopValue q (nodeC (X := X) D ha s χ) := by
  classical
  rw [nodeC,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [loopValue_smul,loopValue_smul,node_complex,loopValue_post,loopValue_post,eq]

lemma nodeC_anti {x : Y} (p : Path x x) :
    loopValue (p.map ((switch D ha).an s).continuous) (nodeC (X := X) D ha s χ) =
      -loopValue p (nodeC (X := X) D ha s χ) := by
  classical
  rw [nodeC,map_sum,map_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let w : N → ℚ := fun j => if j = i then 1 else 0
  have neg := ((into_spec (X := X) D ha s).2
    (into D ha s (nodeClass D ha s w))).mp ⟨_,rfl⟩
  rw [pullH_apply] at neg
  rw [loopValue_smul,loopValue_smul,node_complex,loopValue_post,loopValue_post,
    ← loopValue_pull,neg,map_neg,map_neg,smul_neg]

private lemma complex_sheet (f : C(X.pt s,Y))
    (hz : ∀ w, pullH ℚ f 1 (into D ha s (nodeClass D ha s w)) = 0)
    (c : onec Y) (hc : (cochain ℂ Y).Cycle c)
    (eq : (cochain ℂ Y).cl c = nodeC (X := X) D ha s χ) :
    ∃ k : X.pt s → ℂ, ∀ {x y : X.pt s} (p : Path x y), pathEval (p.map f.continuous) c = k y - k x := by
  classical
  have bd := bdry_of_pathEval_loops (hc.map (Betti.pull ℂ f)) (by
    intro x p
    rw [pathEval_pull,← loopValue_cl _ hc,eq,nodeC,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have h := hz (fun j => if j = i then 1 else 0)
    rw [pullH_apply] at h
    rw [loopValue_smul,node_complex,loopValue_post,← loopValue_pull,h,map_zero,map_zero,smul_zero])
  obtain ⟨b,hb⟩ := bd.exists_d_eq (i := 0) (by decide)
  exact ⟨evalZero b,fun {_ _} p => by rw [← pathEval_pull,← hb,pathEval_d]⟩

private lemma nodeC_primitives (c : onec Y) (hc : (cochain ℂ Y).Cycle c)
    (eq : (cochain ℂ Y).cl c = nodeC (X := X) D ha s χ) :
    ∃ r l : X.pt s → ℂ,
      (∀ {x y : X.pt s} (p : Path x y),
        pathEval (p.map (R).continuous) c = r y - r x ∧
        pathEval (p.map (L₀).continuous) c = l y - l x) ∧
      ∀ i, r (g i) - l (g i) = 2 * χ i := by
  have kr (w : N → ℚ) : pullH ℚ R 1 (into D ha s (nodeClass D ha s w)) = 0 := by
    rw [right_into,node_forget,map_zero]
  have kl (w : N → ℚ) : pullH ℚ L₀ 1 (into D ha s (nodeClass D ha s w)) = 0 := by
    have e : right (X := X) D ha ≫ switch (X := X) D ha = left (X := X) D ha := by apply SFT.Hom.ext';rfl
    have neg := ((into_spec (X := X) D ha s).2 (into D ha s (nodeClass D ha s w))).mp ⟨_,rfl⟩
    rw [← e,SFT.comp_an,pullH_comp_apply,neg,map_neg,kr,neg_zero]
  obtain ⟨r,hr⟩ := complex_sheet (X := X) D ha s χ R kr c hc eq
  obtain ⟨l,hl⟩ := complex_sheet (X := X) D ha s χ L₀ kl c hc eq
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  let a₀ := r (g i) - l (g i) - 2 * χ i
  refine ⟨fun x => r x - a₀,l,fun {x y} p => ⟨by dsimp only;rw [hr];ring,hl p⟩,?_⟩
  intro j
  dsimp only
  let p := PathConnectedSpace.somePath (g i) (g j)
  have b := nodeC_value (X := X) D ha s χ p
  rw [← eq,loopValue_cl _ hc,across,pathEval_trans hc,pathEval_symm hc,outPath,
    pathEval_cast,hr,hl] at b
  unfold a₀
  linear_combination b

include hα hβ in
theorem nodeC_pair :
    ∃ (c d : onec Y) (j : Y → ℂ),
      (cochain ℂ Y).Cycle c ∧ (cochain ℂ Y).Cycle d ∧
      (cochain ℂ Y).cl c = nodeC (X := X) D ha s χ ∧
      (cochain ℂ Y).cl d = nodeC (X := X) D ha s χ ∧
      (∀ x y : X.pt s, ∀ p : Path x y,
        pathEval (p.map (R).continuous) c = α y - α x ∧
        pathEval (p.map (L₀).continuous) c = α x - α y ∧
        pathEval (p.map (R).continuous) d = β y - β x ∧
        pathEval (p.map (L₀).continuous) d = β x - β y) ∧
      (∀ x y : Y, ∀ p : Path x y, pathEval p c - pathEval p d = j y - j x) ∧
      (∀ x, j (R x) = α x - β x ∧ j (L₀ x) = β x - α x) := by
  obtain ⟨w,hw,eq⟩ := Cx.cl_surj (nodeC (X := X) D ha s χ)
  obtain ⟨r,l,values,diff⟩ := nodeC_primitives (X := X) D ha s χ w hw eq
  have lift (f : X.pt s → ℂ) (hf : ∀ i, f (g i) = χ i) :=
    extend_sheet (X := X) D ha s (fun x => f x - r x) (fun x => - f x - l x)
      (fun i => by rw [hf];linear_combination - diff i)
  obtain ⟨u,hu⟩ := lift α hα
  obtain ⟨v,hv⟩ := lift β hβ
  obtain ⟨c,hc,ec,mc⟩ := complex_shift w hw u
  obtain ⟨d,hd,ed,md⟩ := complex_shift w hw v
  refine ⟨c,d,fun z => u z - v z,hc,hd,ec.trans eq,ed.trans eq,?_,?_,?_⟩
  all_goals try dsimp only
  · intro x y p
    rw [mc,md,mc,md,(values p).1,(values p).2,(hu x).1,(hu y).1,(hu x).2,(hu y).2,
      (hv x).1,(hv y).1,(hv x).2,(hv y).2]
    exact ⟨by abel,by abel,by abel,by abel⟩
  · intro x y p
    rw [mc,md]
    abel
  intro x
  rw [(hu x).1,(hv x).1,(hu x).2,(hv x).2]
  exact ⟨by abel,by abel⟩

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.nodeC_pair
end






/-! The two branch primitives on the normalization give a junction
on the whole central fibre, including paths with arbitrary node crossings. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cx Cell Near Near.Vary
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
local notation "onec" X:arg => (cochain ℂ X).E 1

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
local notation "R" => (right D ha).an s
local notation "L₀" => (left D ha).an s
local notation "N" => (nodes (X := X) D ha).pt s
local notation "Y" => (total (X := X) D ha).pt s
local notation "g" => (glue (X := X) D ha).an s
variable [PathConnectedSpace (X.pt s)] [Nonempty ((nodes (X := X) D ha).pt s)]
    [DiscreteTopology ((nodes (X := X) D ha).pt s)] [Finite ((nodes (X := X) D ha).pt s)]
    (χ : (nodes (X := X) D ha).pt s → ℂ) (α β : X.pt s → ℂ)
    (hα : ∀ i : (nodes (X := X) D ha).pt s, α ((glue (X := X) D ha).an s i) = χ i)
    (hβ : ∀ i : (nodes (X := X) D ha).pt s, β ((glue (X := X) D ha).an s i) = χ i)

def Primitive (α : X.pt s → ℂ) (c : onec Y) :=
  ∀ {x y : X.pt s}, ∀ p : Path x y,
    pathEval (p.map (R).continuous) c = α y - α x ∧
    pathEval (p.map (L₀).continuous) c = α x - α y

include hα hβ in
theorem node_junction {Z : Type} (i : Y → Z) (U V : Set Z) (G : Z → ℂ)
    (hr : ∀ x, i (R x) ∈ U ∩ V → G (i (R x)) = α x - β x)
    (hl : ∀ x, i (L₀ x) ∈ U ∩ V → G (i (L₀ x)) = β x - α x) :
    ∃ c d : onec Y, (cochain ℂ Y).Cycle c ∧ (cochain ℂ Y).Cycle d ∧
      (cochain ℂ Y).cl c = nodeC D ha s χ ∧
      (cochain ℂ Y).cl d = nodeC D ha s χ ∧
      Primitive D ha s α c ∧ Primitive D ha s β d ∧ Junction i c d U V G := by
  obtain ⟨c,d,j,hc,hd,cc,cd,k,e,w⟩ := nodeC_pair D ha s χ α β hα hβ
  have val (x : Y) (hx : i x ∈ U ∩ V) : j x = G (i x) := by
    rcases sheet_at D ha x with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact (w v).1.trans (hr v hx).symm
    exact (w v).2.trans (hl v hx).symm
  refine ⟨c,d,hc,hd,cc,cd,fun {x y} p => ⟨(k x y p).1,(k x y p).2.1⟩,
    fun {x y} p => (k x y p).2.2,?_⟩
  intro x y p hx hy
  rw [e x y p,val x hx,val y hy]

theorem node_trace {Z B : Type} [TopologicalSpace Z] {p : C(Z,ℂ)}
    {base : Z → B} {q : ℂ × I → B} (M : Near.Vary.Loop p base q)
    (i : Y ≃ₜ Center p base q) {x y : N} (γ : Path (g x) (g y))
    (tr : ∃ f : C(I × I,Center p base q), (∀ t, f (0,t) = M.central t) ∧
      (∀ t, f (1,t) = i (across D ha s γ t)) ∧ ∀ t, f (t,0) = f (t,1)) :
    ∃ (b : Y) (δ : Path b b),
      (∀ t, (i (δ t)).val = M.f ((⟨0,le_rfl,M.pos⟩,1),t)) ∧
      loopValue δ (nodeC D ha s χ) = 2 * (χ y - χ x) := by
  obtain ⟨f,hf,hg,edge⟩ := tr
  let δ := M.central.map i.symm.continuous
  refine ⟨_,δ,fun t => ?_,?_⟩
  · change (i (i.symm (M.central t))).val = _
    rw [i.apply_symm_apply]
    exact (M.fixed 1 t).symm
  have eq := loop_strip δ (across D ha s γ) ((⟨i.symm,i.symm.continuous⟩ : C(Center p base q,Y)).comp f)
    (fun t => congrArg i.symm (hf t)) (fun t => by
      change i.symm (f (1,t)) = _
      rw [hg,i.symm_apply_apply]) (fun t => congrArg i.symm (edge t))
  exact (nodeC_transfer D ha s χ δ (across D ha s γ) eq).trans (nodeC_value D ha s χ γ)

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.node_junction
#print axioms JSP1045.Prym.Central.node_trace
end



/-! Period of a central node column computed by a lifted doubled path. -/
noncomputable section
set_option maxHeartbeats 380000
set_option quotPrecheck false
namespace JSP1045.Prym.AntiMarking
open AlgebraicGeometry CategoryTheory Function SFT Filter _root_.Topology Set Matrix
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds.MarkedSystems
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : SchFT H.A} {j : X ⟶ X} {R : ArithmeticSystem 2 H n}
    {M : AntiMarking X j R}
    {S : Scheme.{0}} {Y : SFT S} {e : Sp H.A ⟶ S} {c : Cart e X Y}
    {p : C(Y.X.pt ℂ,ℂ)} {q : ℂ × I → S.pt ℂ}
    {L : Near.Vary.Loop p Y.π.pt q} {a : ℝ → H.Mark}

theorem OnEdge.follows {l : n → ℚ} (h : M.OnEdge c L a l) (F : ℝ → n → ℂ) :
    M.Follows c L a F (fun ε => (η ∘ l) ⬝ᵥ F ε) := by
  filter_upwards [OnEdge.period M c L a h] with ε k
  obtain ⟨g,x,γ,e,f⟩ := k
  exact ⟨g,x,γ,e,f (F ε)⟩
end JSP1045.Prym.AntiMarking

namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti Cx Cell Near Near.Vary
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
local notation "𝓕" => 𝓝[>] (0:ℝ)
local notation "onec" X:arg => (cochain ℂ X).E 1

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
local notation "R" => (right D ha).an s
local notation "L₀" => (left D ha).an s
local notation "N" => (nodes (X := X) D ha).pt s
local notation "Y" => (total (X := X) D ha).pt s
local notation "g" => (glue (X := X) D ha).an s
variable [PathConnectedSpace (X.pt s)] [Nonempty ((nodes (X := X) D ha).pt s)]
    [DiscreteTopology ((nodes (X := X) D ha).pt s)] [Finite ((nodes (X := X) D ha).pt s)]
    (χ : (nodes (X := X) D ha).pt s → ℂ) (α β : X.pt s → ℂ)
    (hα : ∀ i : (nodes (X := X) D ha).pt s, α ((glue (X := X) D ha).an s i) = χ i)
    (hβ : ∀ i : (nodes (X := X) D ha).pt s, β ((glue (X := X) D ha).an s i) = χ i)

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {p : C(A,ℂ)}
    {d : C(A,A)} {base : A → B} {q : ℂ × I → B} {S : Set A}
    {K : LoopKit p base q d S} {U V : Set A} {M : Near.Vary.Loop p base q}
    {Z : ℝ → Type} [∀ ε, TopologicalSpace (Z ε)]
    {j : ∀ ε, Z ε → A} {c b : ∀ ε, (cochain ℂ (Z ε)).E 1}
    {f : ℝ → ℂ} {z : ∀ ε, cohom ℂ (Z ε) 1}

theorem node_period (i : Y ≃ₜ Center p base q) {G : A → ℂ}
    {w w' : onec Y} (cw : (cochain ℂ Y).Cycle w) (cw' : (cochain ℂ Y).Cycle w')
    (ew : (cochain ℂ Y).cl w = nodeC D ha s χ) (ew' : (cochain ℂ Y).cl w' = nodeC D ha s χ)
    (ju : Junction (fun t => (i t).val) w w' U V G)
    (step : Border j c b U V G) (hd : MapsTo d U U) (hv : MapsTo d V V)
    (loc : M.Located K U V ∨ M.Located K V U) (read : JSP1045.Prym.Near.Vary.Reading j z M f)
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε) ∧ (cochain ℂ (Z ε)).cl (c ε) = z ε)
    (hb : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (b ε) ∧ (cochain ℂ (Z ε)).cl (b ε) = z ε)
    (left : CentralTrace j c K U (fun t => (i t).val) w)
    (right : CentralTrace j b K V (fun t => (i t).val) w')
    {t : Y} (δ : Path t t) (e : ∀ v, (i (δ v)).val = M.f ((⟨0,le_rfl,M.pos⟩,1),v)) :
    Tendsto f 𝓕 (𝓝 (loopValue δ (nodeC D ha s χ))) := by
  rcases loc with l|l
  · rw [← ew]
    exact step.limit hd hv l read hc hb cw cw' (ew.trans ew'.symm) ju
      left right δ e
  rw [← ew']
  exact step.flip.limit hv hd l read hb hc cw' cw (ew'.trans ew.symm) ju.flip
    right left δ e

theorem node_limit (i : Y ≃ₜ Center p base q) {G : A → ℂ}
    {w w' : onec Y} (cw : (cochain ℂ Y).Cycle w) (cw' : (cochain ℂ Y).Cycle w')
    (ew : (cochain ℂ Y).cl w = nodeC D ha s χ) (ew' : (cochain ℂ Y).cl w' = nodeC D ha s χ)
    (ju : Junction (fun t => (i t).val) w w' U V G)
    (step : Border j c b U V G) (hd : MapsTo d U U) (hv : MapsTo d V V)
    (loc : M.Located K U V ∨ M.Located K V U)
    (time : ∀ x, p (d x) = p x) (bt : ∀ x, base (d x) = base x)
    (sw : ∀ x, (i ((switch D ha).an s x)).val = d (i x).val)
    (read : ∃ f₁ f₂ : ℝ → ℂ, JSP1045.Prym.Near.Vary.Reading j z M f₁ ∧ JSP1045.Prym.Near.Vary.Reading j z (M.deckLoop d time bt) f₂ ∧
      ∀ᶠ ε in 𝓕, f ε = f₁ ε - f₂ ε)
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε) ∧ (cochain ℂ (Z ε)).cl (c ε) = z ε)
    (hb : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (b ε) ∧ (cochain ℂ (Z ε)).cl (b ε) = z ε)
    (left : CentralTrace j c K U (fun t => (i t).val) w)
    (right : CentralTrace j b K V (fun t => (i t).val) w')
    {x y : N} (γ : Path (g x) (g y))
    (tr : ∃ F : C(I × I,Center p base q), (∀ t, F (0,t) = M.central t) ∧
      (∀ t, F (1,t) = i (across D ha s γ t)) ∧ ∀ t, F (t,0) = F (t,1)) :
    Tendsto f 𝓕 (𝓝 (4 * (χ y - χ x))) := by
  obtain ⟨f₁,f₂,h₁,h₂,fe⟩ := read
  obtain ⟨t,δ,e,v⟩ := node_trace D ha s χ M i γ tr
  have l₁ := node_period D ha s χ i cw cw' ew ew' ju step hd hv loc h₁ hc hb left right δ e
  have loc₂ := loc.imp (fun h => h.deckLoop time bt) (fun h => h.deckLoop time bt)
  have l₂ := node_period D ha s χ i cw cw' ew ew' ju step hd hv loc₂ h₂ hc hb left right
    (δ.map ((switch D ha).an s).continuous) (fun t => (sw _).trans (congrArg d (e t)))
  have anti := nodeC_anti D ha s χ δ
  have feq : f =ᶠ[𝓕] fun ε => f₁ ε - f₂ ε := fe
  have lim := (l₁.sub l₂).congr' feq.symm
  rw [anti,v,show (2 * (χ y - χ x) - -(2 * (χ y - χ x))) = 4 * (χ y - χ x) by ring] at lim
  exact lim

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.node_limit
end
