import JSP1045.PrymFilSlow
import JSP1045.PrymFilStrip
import JSP1045.PrymNormalizeExact




/-! A fixed finite collection of doubled paths computes the class of
the limiting vector, after the individual lifts have all been chosen. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Filter _root_.Topology Matrix
open OAI.NumberTheory.Transcendence Betti Cell
open Near Near.Corners Near.Corners.Comparison
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)

abbrev TestIndex :=
  Σ x y : (nodes (X := X) D ha).pt s, Path ((glue D ha).an s x) ((glue D ha).an s y)

def testForm (i : TestIndex D ha s) : (pair (glue D ha)).HB s ℚ 1 →ₗ[ℚ] ℚ where
  toFun z := loopValue (across D ha s i.2.2) (into D ha s z)
  map_add' _ _ := by rw [map_add,map_add]
  map_smul' _ _ := by rw [map_smul,loopValue_smul,RingHom.id_apply]

theorem detect [PathConnectedSpace (X.pt s)] [Nonempty ((nodes (X := X) D ha).pt s)]
    (z w : (pair (glue D ha)).HB s ℚ 1)
    (h : ∀ i, testForm D ha s i z = testForm D ha s i w) : z = w := by
  obtain ⟨inj,e⟩ := into_spec D ha s
  exact inj (across_ext D ha s ((e _).mp ⟨_,rfl⟩) ((e _).mp ⟨_,rfl⟩)
    fun x y p => h ⟨x,y,p⟩)

variable {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {E N : Set M} {V : Set ℂ} {ε : ℝ} {C : Corners p d E N}
    (h : (total D ha).pt s ≃ₜ fiber p 0)
    (e : ∀ x, p (d x) = p x)
    (deck : ∀ z, h ((switch D ha).an s z) = onLevel (U := {(0:ℂ)}) d e (h z))
    {n : Type} [Fintype n] [DecidableEq n]

include deck in
theorem measured [PathConnectedSpace (X.pt s)] [Nonempty ((nodes (X := X) D ha).pt s)]
    (nod : Nodal p N) (sw : ∀ x ∈ N, SwapChart p d x)
    (two : TwoComponents p) (hv : V ∈ 𝓝 (0:ℂ)) (C : Corners p d E N)
    (P : Matrix n n ℚ)
    (z : (pair (glue D ha)).HB s ℚ 1) (v : n → ℂ) (nil : P * P = 0)
    (m : ∀ ε : ℝ, C.Comparison V (ε^2) →
      ((n → ℚ) ≃ₗ[ℚ] minusSpace d e (ε^2)) → Prop)
    (avail : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ J φ, m ε J φ)
    (test : ∀ i, ∃ l : n → ℚ, (η ∘ l) ⬝ᵥ v = η (testForm D ha s i z) ∧
      (η ∘ l) ⬝ᵥ (P.map η *ᵥ v) = 0 ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ J φ, m ε J φ →
        ∀ t, l ⬝ᵥ φ.symm (specializeMinus D ha s h e deck J t) = testForm D ha s i t) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ J φ, m ε J φ →
      (∀ w, φ (P *ᵥ w) = J.logMinus e (φ w)) →
      v = η ∘ φ.symm (specializeMinus D ha s h e deck J z) := by
  have sq : Tendsto (fun x : ℝ => x^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_right nhdsWithin_le_nhds).pow 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sq_pos_of_pos (show 0 < x from hx)
  have ex := sq.eventually (nod.range_eq_ker sw two hv)
  have fd : FiniteDimensional ℚ ((pair (glue D ha)).HB s ℚ 1) := by
    obtain ⟨ε,e₁,J,φ,_⟩ := (ex.and avail).exists
    have inj := (specialize_equiv D ha s h e deck J (e₁ J.S J.spec J.T J.tr)).1
    exact FiniteDimensional.of_injective
      (φ.symm.toLinearMap.comp (specializeMinus D ha s h e deck J)) (φ.symm.injective.comp inj)
  obtain ⟨rows,det⟩ := finite_tests (testForm D ha s) (detect D ha s)
  choose l a c b using test
  filter_upwards [ex,(eventually_all_finite rows.finite_toSet).mpr (fun i _ => b i)] with ε ex₀ ht
  intro J φ hm lg
  have eq := (specialize_equiv D ha s h e deck J (ex₀ J.S J.spec J.T J.tr)).2
  let A := φ.symm.toLinearMap.comp (specializeMinus D ha s h e deck J)
  have im : P.mulVecLin.ker ≤ A.range := by
    intro w hw
    have mem : φ w ∈ (J.logMinus e).ker := by
      apply LinearMap.mem_ker.mpr
      rw [← lg,show P *ᵥ w = 0 from hw,map_zero]
    rw [← eq] at mem
    obtain ⟨u,hu⟩ := mem
    exact ⟨u,φ.symm_apply_eq.mpr hu⟩
  have kv : P.map η *ᵥ v = 0 := by
    have kv' : P.map η *ᵥ P.map η *ᵥ v = 0 := by
      rw [mulVec_mulVec,← Matrix.map_mul,nil,Matrix.map_zero _ (_root_.map_zero _),zero_mulVec]
    have d := read_limit _ rows det A P im 0 _ kv' (fun i hi =>
      ⟨l i,ht i hi J φ hm,by rw [c i,map_zero,map_zero]⟩)
    rw [d,map_zero]
    exact funext fun _ => map_zero _
  exact read_limit _ rows det A P im z v kv (fun i hi => ⟨l i,ht i hi J φ hm,a i⟩)
end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.measured
end


/-! A lifted loop computes the value on the central specialization
throughout a sufficiently small common tube. -/
noncomputable section
namespace JSP1045.Prym.Near.LiftedLoop
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} (L : LiftedLoop p)
    {Y : Type} [TopologicalSpace Y] {y : Y} {h : Y ≃ₜ fiber p 0} {γ : Path y y}

theorem Represents.value (rep : L.Represents h γ) {V : Set ℂ} (hv : V ∈ 𝓝 (0:ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ e : ε ∈ Ico 0 L.r, ∀ {S : H p 0 →ₗ[ℚ] H p (ε^2:ℝ)},
      Specializes p V (ε^2) S → ∀ z : H p 0,
      loopValue (L.nearby e) (S z) = loopValue (γ.map h.continuous) z := by
  have t : Tendsto (fun u : ℝ => (u:ℂ)^2) (𝓝 0) (𝓝 0) :=
    (Complex.continuous_ofReal.pow 2).tendsto' _ _ (by simp)
  obtain ⟨δ,pos,hδ⟩ := Metric.eventually_nhds_iff.mp (t.eventually hv)
  filter_upwards [Ioo_mem_nhdsGT (lt_min L.pos pos)] with ε he
  obtain ⟨ep,lt⟩ := he
  obtain ⟨sm,small⟩ := lt_min_iff.mp lt
  refine ⟨⟨ep.le,sm⟩,?_⟩
  intro S s z
  let j (i : I) : Ico 0 L.r := ⟨(i:ℝ)*ε,mul_nonneg i.prop.1 ep.le,
    (mul_le_of_le_one_left ep.le i.prop.2).trans_lt sm⟩
  have hj : Continuous j := by unfold j;fun_prop
  let f : C(I × I,X) := ⟨fun u => L.f (j u.1,u.2),by fun_prop⟩
  have zero : j 0 = L.zero := Subtype.ext (by simp [j,zero])
  have one : j 1 = ⟨ε,ep.le,sm⟩ := Subtype.ext (by simp [j])
  rw [← rep z]
  refine (s.loop L.central (L.nearby _) f ?_ ?_ ?_ (fun i => L.edge (j i)) z).symm.symm
  · intro u
    change p (L.f (j u.1,u.2)) ∈ V
    rw [L.time]
    apply hδ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (j u.1).prop.1]
    exact (mul_le_of_le_one_left ep.le u.1.prop.2).trans_lt small
  · intro i
    change L.f (j 0,i) = L.f (L.zero,i)
    rw [zero]
  · intro i
    change L.f (j 1,i) = L.f (⟨ε,ep.le,sm⟩,i)
    rw [one]

end JSP1045.Prym.Near.LiftedLoop
end

noncomputable section
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Filter _root_.Topology Matrix
open OAI.NumberTheory.Transcendence Betti Cell
open Near Near.Corners Near.Corners.Comparison
variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
    {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {E N : Set M} {V : Set ℂ} {C : Corners p d E N}
    (h : (total D ha).pt s ≃ₜ fiber p 0)
    (e : ∀ x, p (d x) = p x)
    (deck : ∀ z, h ((switch D ha).an s z) = onLevel (U := {(0:ℂ)}) d e (h z))

include deck in
theorem test_lift (hv : V ∈ 𝓝 (0:ℂ)) (C : Corners p d E N)
    (i : TestIndex D ha s) (l : LiftedLoop p)
    (rep : l.Represents h (across D ha s i.2.2)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ g : ε ∈ Ico 0 l.r,
      ∀ J : C.Comparison V (ε^2), ∀ t, loopValue (l.nearby g)
        (specializeMinus D ha s h e deck J t).val = testForm D ha s i t := by
  filter_upwards [LiftedLoop.Represents.value l rep hv] with ε val
  obtain ⟨g,f⟩ := val
  refine ⟨g,fun J t => ?_⟩
  change loopValue _ (J.S (moved D ha s h t)) = loopValue _ (into D ha s t)
  rw [f J.spec,moved,LinearMap.comp_apply,pullH_apply,loopValue_pull]
  exact DFunLike.congr_fun (loopValue_congr
    (q := across D ha s i.2.2) (fun _ => h.symm_apply_apply _)) _

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.test_lift
end


/-! The same rational period row reads every specialization,
even when the chosen logarithmic coordinate frame varies. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Filter _root_.Topology Matrix
open OAI.NumberTheory.Transcendence Betti Cell
open Near Near.Corners Near.Corners.Comparison
local notation "η" => algebraMap ℚ ℂ
variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
    {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {E N : Set M} {V : Set ℂ} {C : Corners p d E N}
    (h : (total D ha).pt s ≃ₜ fiber p 0)
    (e : ∀ x, p (d x) = p x)
    (deck : ∀ z, h ((switch D ha).an s z) = onLevel (U := {(0:ℂ)}) d e (h z))
    {n : Type} [Fintype n] [DecidableEq n]

include deck in
theorem return_graph [PathConnectedSpace (X.pt s)] [Nonempty ((nodes (X := X) D ha).pt s)]
    [DiscreteTopology ((nodes (X := X) D ha).pt s)]
    (nod : Nodal p N) (sw : ∀ x ∈ N, SwapChart p d x)
    (two : TwoComponents p) (hv : V ∈ 𝓝 (0:ℂ)) (C : Corners p d E N)
    (P : Matrix n n ℚ)
    (χ : (nodes (X := X) D ha).pt s → ℚ) (v : n → ℂ) (nil : P * P = 0)
    (m : ∀ ε : ℝ, C.Comparison V (ε^2) →
      ((n → ℚ) ≃ₗ[ℚ] minusSpace d e (ε^2)) → Prop)
    (avail : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ J φ, m ε J φ)
    (test : ∀ i : TestIndex D ha s, ∃ (l : n → ℚ) (L : LiftedLoop p),
      L.Represents h (across D ha s i.2.2) ∧
      (η ∘ l) ⬝ᵥ v = η (2 * (χ i.2.1 - χ i.1)) ∧
      (η ∘ l) ⬝ᵥ (P.map η *ᵥ v) = 0 ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ g : ε ∈ Ico 0 L.r, ∀ J φ, m ε J φ →
        ∀ w, l ⬝ᵥ w = loopValue (L.nearby g) (φ w).val) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ J φ, m ε J φ →
      (∀ w, φ (P *ᵥ w) = J.logMinus e (φ w)) →
      ∃ x : n → ℚ, v = η ∘ x ∧
        (φ x).val = J.S (moved D ha s h (nodeClass D ha s χ)) := by
  have test' (i : TestIndex D ha s) :
      ∃ l : n → ℚ, (η ∘ l) ⬝ᵥ v = η (testForm D ha s i (nodeClass D ha s χ)) ∧
      (η ∘ l) ⬝ᵥ (P.map η *ᵥ v) = 0 ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ J φ, m ε J φ →
        ∀ t, l ⬝ᵥ φ.symm (specializeMinus D ha s h e deck J t) = testForm D ha s i t := by
    obtain ⟨l,R,r,k,pv,a⟩ := test i
    refine ⟨l,k.trans (congrArg η (node_value D ha s χ i.2.2).symm),pv,?_⟩
    filter_upwards [test_lift D ha s h e deck hv C i R r,a] with ε b u
    obtain ⟨g,b⟩ := b
    intro J φ hm t
    rw [u g J φ hm,φ.apply_symm_apply,b]
  filter_upwards [measured D ha s h e deck nod sw two hv C P _ v nil m avail test'] with ε r
  intro J φ hm log
  exact ⟨_,r J φ hm log,congrArg Subtype.val (φ.apply_symm_apply _)⟩
end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.return_graph
end


/-! Recovery of a nonzero rational image vector and its open class. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Filter _root_.Topology Matrix
open OAI.NumberTheory.Transcendence Betti Cell
open Near Near.Corners Near.Corners.Comparison
local notation "η" => algebraMap ℚ ℂ
variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
    {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {E N : Set M} {V : Set ℂ} {C : Corners p d E N}
    (h : (total D ha).pt s ≃ₜ fiber p 0)
    (e : ∀ x, p (d x) = p x)
    (deck : ∀ z, h ((switch D ha).an s z) = onLevel (U := {(0:ℂ)}) d e (h z))
    {n : Type} [Fintype n] [DecidableEq n]

include deck in
theorem join_graph [PathConnectedSpace (X.pt s)] [Nonempty ((nodes (X := X) D ha).pt s)]
    [DiscreteTopology ((nodes (X := X) D ha).pt s)]
    (nod : Nodal p N) (sw : ∀ x ∈ N, SwapChart p d x)
    (two : TwoComponents p) (hv : V ∈ 𝓝 (0:ℂ)) (C : Corners p d E N)
    (P : Matrix n n ℚ)
    (χ : (nodes (X := X) D ha).pt s → ℚ) (v : n → ℂ) (nil : P * P = 0)
    {l : Type} {W : Type} [AddCommGroup W] [Module ℚ W]
    (rel : (n → ℚ) → (l → ℚ) → Prop)
    (forget : (l → ℚ) → W)
    (m : ∀ ε : ℝ, C.Comparison V (ε^2) →
      ((n → ℚ) ≃ₗ[ℚ] minusSpace d e (ε^2)) → Prop)
    (read : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ J φ, m ε J φ ∧
      (∀ w, φ (P *ᵥ w) = J.logMinus e (φ w)) ∧
      ∀ x, (φ x).val = J.S (moved D ha s h (nodeClass D ha s χ)) →
        x ≠ 0 ∧ P *ᵥ x = 0 ∧ x ∈ P.mulVecLin.range ∧ ∃ w, rel x w ∧ w ≠ 0 ∧ forget w = 0)
    (test : ∀ i : TestIndex D ha s, ∃ (l : n → ℚ) (L : LiftedLoop p),
      L.Represents h (across D ha s i.2.2) ∧
      (η ∘ l) ⬝ᵥ v = η (2 * (χ i.2.1 - χ i.1)) ∧
      (η ∘ l) ⬝ᵥ (P.map η *ᵥ v) = 0 ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ g : ε ∈ Ico 0 L.r, ∀ J φ, m ε J φ →
        ∀ w, l ⬝ᵥ w = loopValue (L.nearby g) (φ w).val) :
    ∃ (x : n → ℚ) (w : l → ℚ), v = η ∘ x ∧ x ≠ 0 ∧ P *ᵥ x = 0 ∧ x ∈ P.mulVecLin.range ∧
      rel x w ∧ w ≠ 0 ∧ forget w = 0 := by
  have avail : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ J φ, m ε J φ :=
    read.mono fun ε c => c.imp fun J t => t.imp fun φ u => u.1
  have q := return_graph D ha s h e deck nod sw two hv C P χ v nil m avail test
  obtain ⟨ε,r,J,φ,b,l,f⟩ := (q.and read).exists
  obtain ⟨x,eq,sp⟩ := r J φ b l
  obtain ⟨nz,ker,im,w,hw,nw,fw⟩ := f x sp
  exact ⟨x,w,eq,nz,ker,im,hw,nw,fw⟩

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.join_graph
end
