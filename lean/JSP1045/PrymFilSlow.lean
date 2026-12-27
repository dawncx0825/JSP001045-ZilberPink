import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import JSP1045.PrymNearSpec
import JSP1045.PrymNearFlat
import JSP1045.PrymNearCarriage
import JSP1045.PrymFilNodeClass
import JSP1045.PrymNeckGrowth



/-! Lifting a loop through the tube preserves evaluation of every
specialized cohomology class, even if its base point moves. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {x y : X}
attribute [local instance] Betti.contractible_interval

lemma loop_strip (a : Path x x) (b : Path y y) (f : C(I × I,X))
    (left : ∀ t, f (0,t) = a t) (right : ∀ t, f (1,t) = b t)
    (edge : ∀ t, f (t,0) = f (t,1)) (z : cohom ℚ X 1) :
    loopValue a z = loopValue b z := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj z
  obtain ⟨u,hu⟩ := (Cx.exact_iff.mp (cohom_subsingleton_contractible (by decide)) _
      (hc.map (pull ℚ f))).exists_d_eq (i := 0) (by decide)
  have val (g : C(I,I × I)) :
      pathEval (⟨g,rfl,rfl⟩ : Path (g 0) (g 1)) ((pull ℚ f).f 1 c) =
        evalZero u (g 1) - evalZero u (g 0) := by rw [← hu,pathEval_d]
  let l (i : I) : C(I,I × I) := ⟨fun t => (i,t),by fun_prop⟩
  let r (i : I) : C(I,I × I) := ⟨fun t => (t,i),by fun_prop⟩
  have eql := val (l 0)
  have eqr := val (l 1)
  have bot := val (r 0)
  have top := val (r 1)
  rw [pathEval_pull,pathEval_congr (q := a) left] at eql
  rw [pathEval_pull,pathEval_congr (q := b) right] at eqr
  rw [pathEval_pull] at top
  rw [pathEval_pull,pathEval_congr (q := (⟨r 1,rfl,rfl⟩ :
    Path (r 1 0) (r 1 1)).map f.continuous) edge,top] at bot
  rw [loopValue_cl _ hc,loopValue_cl _ hc,eql,eqr]
  dsimp only [l,r,ContinuousMap.coe_mk] at bot ⊢
  linarith

variable {p : C(X,ℂ)} {D : Set ℂ} {ε : ℝ} {S : H p 0 →ₗ[ℚ] H p ε}
    {x₀ : fiber p 0} {x₁ : fiber p ε}

theorem Specializes.loop (s : Specializes p D ε S)
    (a : Path x₀ x₀) (b : Path x₁ x₁) (f : C(I × I,X))
    (mem : ∀ v, p (f v) ∈ D)
    (left : ∀ t, f (0,t) = a t) (right : ∀ t, f (1,t) = b t)
    (edge : ∀ t, f (t,0) = f (t,1)) (z : H p 0) :
    loopValue b (S z) = loopValue a z := by
  obtain ⟨v,rfl⟩ := s.all z
  rw [s.factor,restrict,restrict,pullH_apply,pullH_apply,loopValue_pull,loopValue_pull]
  let g : C(I × I,tube p D) := ⟨fun u => ⟨f u,mem u⟩,by fun_prop⟩
  exact (loop_strip _ _ g (fun t => Subtype.ext (left t)) (fun t => Subtype.ext (right t))
    (fun t => Subtype.ext (edge t)) v).symm

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Specializes.loop
end




/-! Transport of loop periods on the smooth part. Both the loop and
its base point may vary, and only their ambient lifts are needed. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell
open scoped unitInterval
open Near
variable {T S : Scheme.{0}} {Y : SFT T} {X : SFT S} {e : T ⟶ S}
    (c : SFT.Cart e Y X)
    {B : Type} [TopologicalSpace B] {u v : B}
    (f : C(B,T.pt ℂ)) (γ : Path u v)

lemma loop_through (st : (single Y).Stiff (SFT.anOver T) f)
    {x : Y.pt (f u)} {y : Y.pt (f v)} (a : Path x x) (b : Path y y)
    (w : C(I × I,X.X.pt ℂ))
    (hw : ∀ z, X.π.pt (w z) = e.pt (f (γ z.1)))
    (l : ∀ i, w (0,i) = c.hom.pt (a i).val)
    (r : ∀ i, w (1,i) = c.hom.pt (b i).val)
    (edge : ∀ t, w (t,0) = w (t,1))
    (z : (single Y).HB (f u) ℚ 1) :
    loopValue a (singleB (f u) ℚ 1 Y z) =
      loopValue b (singleB (f v) ℚ 1 Y (st.tr ℚ 1 (.mk γ) z)) := by
  obtain ⟨j,hj⟩ := trace_exists c f γ (⟨Prod.fst,continuous_fst⟩ : C(I × I,I)) w hw
  obtain ⟨d,dl,dr⟩ := probe_single st γ z
  have le : pullH ℚ (enter Y f γ 0 γ.source) 1 d = singleB (f u) ℚ 1 Y z := dl
  have re : pullH ℚ (enter Y f γ 1 γ.target) 1 d =
      singleB (f v) ℚ 1 Y (st.tr ℚ 1 (.mk γ) z) := dr
  rw [← le,← re,pullH_apply,pullH_apply,loopValue_pull,loopValue_pull]
  refine loop_strip _ _ j ?_ ?_ ?_ d
  · intro i
    exact trace_unique c f γ ((hj (0,i)).2.trans (l i)) (hj (0,i)).1
  · intro i
    exact trace_unique c f γ ((hj (1,i)).2.trans (r i)) (hj (1,i)).1
  intro i
  exact trace_unique c f γ ((hj (i,0)).2.trans ((edge i).trans (hj (i,1)).2.symm))
    ((hj (i,0)).1.trans (hj (i,1)).1.symm)

end JSP1045.Prym.Central
end

noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Matrix Function Module
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds GeometricFamilies MarkedSystems
open scoped unitInterval
variable {H : Hall} {X : SchFT H.A} {j : X ⟶ X}
    {k : Type} [Fintype k] [DecidableEq k]
    {B : ArithmeticSystem 2 H k} (A : AntiMarking X j B)
    {S : Scheme.{0}} {Y : SFT S} {e : Sp H.A ⟶ S} (c : SFT.Cart e X Y)
    {s t : H.Mark} {x : X.pt (H.seat (H.loc s))} {y : X.pt (H.seat (H.loc t))}

def AntiMarking.evalLoop (a : Path x x) : (k → ℚ) →ₗ[ℚ] ℚ where
  toFun v := loopValue a (singleB _ ℚ 1 X (A.coord s v).val)
  map_add' _ _ := by rw [map_add,Submodule.coe_add,map_add,map_add]
  map_smul' _ _ := by rw [map_smul,Submodule.coe_smul,map_smul,loopValue_smul,
    RingHom.id_apply]

theorem AntiMarking.evalLoop_eq (st : (single X).Stiff (SFT.anOver _) H.seat)
    (γ : Path s t) (a : Path x x) (b : Path y y)
    (w : C(I × I,Y.X.pt ℂ))
    (hw : ∀ z, Y.π.pt (w z) = e.pt (H.seat (H.loc (γ z.1))))
    (l : ∀ i, w (0,i) = c.hom.pt (a i).val)
    (r : ∀ i, w (1,i) = c.hom.pt (b i).val)
    (edge : ∀ i, w (i,0) = w (i,1)) :
    A.evalLoop (s := s) a = A.evalLoop (s := t) b := by
  apply LinearMap.ext
  intro v
  have m := Central.loop_through c H.seat (γ.map H.loc.continuous) st a b w hw l r edge
    (A.coord s v).val
  rw [A.marked_tr st s t γ v] at m
  exact m
end JSP1045.Prym
#print axioms JSP1045.Prym.AntiMarking.evalLoop_eq
end


/-! Recover a rational limiting vector from finitely many tests on
the central fibre. The test radius may depend on the individual path. -/
noncomputable section
namespace JSP1045.Prym.Central
open Function Filter Matrix
local notation "η" => algebraMap ℚ ℂ

variable {W ι n : Type} [AddCommGroup W] [Module ℚ W] [Fintype n]

theorem finite_tests [FiniteDimensional ℚ W] (B : ι → W →ₗ[ℚ] ℚ)
    (det : ∀ z w, (∀ i, B i z = B i w) → z = w) :
    ∃ s : Finset ι, ∀ z w, (∀ i ∈ s, B i z = B i w) → z = w := by
  classical
  suffices ∀ U : Submodule ℚ W, ∃ s : Finset ι, ∀ z ∈ U, (∀ i ∈ s, B i z = 0) → z = 0 by
    obtain ⟨s,h⟩ := this ⊤
    exact ⟨s,fun z w e => sub_eq_zero.mp (h _ Submodule.mem_top
      fun i hi => by rw [map_sub,e i hi,sub_self])⟩
  intro U
  have wf : WellFounded ((· < ·) : Submodule ℚ W → Submodule ℚ W → Prop) := wellFounded_lt
  induction U using wf.induction with
  | h U ih =>
    by_cases h : ∀ z ∈ U, z = (0 : W)
    · exact ⟨∅,fun z hz _ => h z hz⟩
    push Not at h
    obtain ⟨z,hz,nz⟩ := h
    obtain ⟨i,hi⟩ : ∃ i, B i z ≠ 0 := by
      by_contra! H
      exact nz (det z 0 fun j => by rw [H,map_zero])
    have sub : U ⊓ (B i).ker < U :=
      ⟨inf_le_left,fun g => hi (LinearMap.mem_ker.mp (g hz).2)⟩
    obtain ⟨s,h⟩ := ih _ sub
    exact ⟨insert i s,fun w hw e => h w ⟨hw,e i (Finset.mem_insert_self ..)⟩
      fun j hj => e j (Finset.mem_insert_of_mem hj)⟩

lemma project_read (φ : ℂ →ₗ[ℚ] ℚ) (a : n → ℚ) (v : n → ℂ) :
    φ ((η ∘ a) ⬝ᵥ v) = a ⬝ᵥ (φ ∘ v) := by
  rw [dotProduct,dotProduct,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    change φ (η (a i) * v i) = a i * φ (v i)
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]

lemma project_one (φ : ℂ →ₗ[ℚ] ℚ) (q : ℚ) : φ (η q) = φ 1 * q := by
  rw [← mul_one (η q),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem read_limit (B : ι → W →ₗ[ℚ] ℚ) (s : Finset ι)
    (det : ∀ z w, (∀ i ∈ s, B i z = B i w) → z = w)
    (A : W →ₗ[ℚ] (n → ℚ)) (P : Matrix n n ℚ)
    (im : P.mulVecLin.ker ≤ A.range)
    (z : W) (v : n → ℂ) (hv : P.map η *ᵥ v = 0)
    (h : ∀ i ∈ s, ∃ a : n → ℚ, (∀ w, a ⬝ᵥ A w = B i w) ∧
      (η ∘ a) ⬝ᵥ v = η (B i z)) : v = η ∘ A z := by
  have test (φ : ℂ →ₗ[ℚ] ℚ) : φ ∘ v = φ 1 • A z := by
    have hk : φ ∘ v ∈ P.mulVecLin.ker := by
      apply LinearMap.mem_ker.mpr
      funext i
      change (fun j => P i j) ⬝ᵥ (φ ∘ v) = 0
      rw [← project_read]
      exact (congrArg φ (congrFun hv i)).trans (map_zero φ)
    obtain ⟨w,hw⟩ := im hk
    have e : w = φ 1 • z := by
      apply det
      intro i hi
      obtain ⟨a,r,g⟩ := h i hi
      rw [← r w,hw,← project_read,g,project_one,map_smul,smul_eq_mul]
    rw [← hw,e,map_smul]
  funext i
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun φ => ?_
  rw [map_sub,sub_eq_zero]
  exact (congrFun (test φ) i).trans (project_one φ _).symm

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.read_limit
end



/-! A separating rational family of period rows suffices to estimate
the full column. There need not be a common radius for the whole family. -/
noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.Neck
open Matrix Function Filter _root_.Topology
local notation "η" => algebraMap ℚ ℂ
variable {n ι : Type} [Fintype n]

theorem Slow.by_rows (l : ι → n → ℚ)
    (sep : ∀ v w : n → ℚ, (∀ i, l i ⬝ᵥ v = l i ⬝ᵥ w) → v = w)
    (f : ℝ → n → ℂ)
    (h : ∀ i, Slow (fun ε => (η ∘ l i) ⬝ᵥ f ε)) (i : n) :
    Slow (fun ε => f ε i) := by
  classical
  let L (j : ι) : (n → ℚ) →ₗ[ℚ] ℚ := {
    toFun := fun v => l j ⬝ᵥ v
    map_add' := fun _ _ => dotProduct_add ..
    map_smul' := fun _ _ => dotProduct_smul ..
  }
  obtain ⟨s,det⟩ := Central.finite_tests L sep
  let A : Matrix s n ℚ := Matrix.of fun j => l j.val
  have inj : Injective A.mulVecLin := fun v w e => det _ _ fun j hj => congrFun e ⟨j,hj⟩
  obtain ⟨R,eq⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let B := LinearMap.toMatrix' R
  have left : B * A = 1 := by
    apply mulVec_injective
    funext v
    rw [← mulVec_mulVec,one_mulVec]
    exact (LinearMap.toMatrix'_mulVec R _).trans (LinearMap.congr_fun eq v)
  have e : B.map η * A.map η = 1 := by
    rw [← Matrix.map_mul,left,Matrix.map_one _ (map_zero _) (map_one _)]
  intro k
  let t (ε : ℝ) := ((ε:ℂ)^2 * (Real.log (ε^2) : ℂ)^k)
  have m : Tendsto (fun ε => t ε • (A.map η *ᵥ f ε)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j => h j.val k
  have d : Continuous (fun v => B.map η *ᵥ v) := by
    exact continuous_const.matrix_mulVec continuous_id
  have q := (d.tendsto 0).comp m
  simp only [Function.comp_def,mulVec_smul,mulVec_mulVec,e,one_mulVec,mulVec_zero] at q
  exact tendsto_pi_nhds.mp q i

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.Slow.by_rows
end
