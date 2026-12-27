import JSP1045.PinkGrowthLattice
import JSP1045.PinkGrowthShortest
import OAI.AlgebraicGeometry.ZilberPink.Pink.PurePolarization

/-! The systole of the adjoint lattice in a real adjoint group. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Matrix OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator InnerProductSpace

variable {G : QGrp} {ι : Type} [Fintype ι] {h : Hodge G}

lemma LieFrame.index_nonempty (b : LieFrame G ι) (s : ¬ G.CompactType) : Nonempty ι := by
  by_contra! e
  have fin : Finite G := G.api.lieOf_bot_iff.mp (by
    apply bot_unique
    intro X hX
    have a : (⟨X,hX⟩ : G.lie) = 0 :=
      b.b.equivFun.injective (Subsingleton.elim _ _)
    exact congrArg Subtype.val a)
  exact s (Set.toFinite _).isCompact

lemma AtHodge.extend (A : AtHodge h) :
    ∃ P : G.Mat →L[ℝ] Eucl (RealLie G), ∀ v, P (matR G v) = A.J v := by
  have inj : Function.Injective (matR G) := fun _ _ e => Subtype.ext (Subtype.ext e)
  obtain ⟨p,hp⟩ := (matR G).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨(A.J.toLinearMap.comp p).toContinuousLinearMap,fun v =>
    congrArg A.J (DFunLike.congr_fun hp v)⟩

lemma AtHodge.bound (A : AtHodge h) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x y, ‖A.J ⁅x,y⁆‖ ≤ B * ‖A.J x‖ * ‖A.J y‖) ∧
      ∀ x, ‖matR G x‖ ≤ B * ‖A.J x‖ := by
  let F := ((matR G).comp A.J.symm.toLinearMap).toContinuousLinearMap
  obtain ⟨P,p⟩ := A.extend
  obtain ⟨a,ha,fa⟩ := F.bound
  obtain ⟨c,hc,pc⟩ := P.bound
  have b (x) : ‖matR G x‖ ≤ a * ‖A.J x‖ := by
    have r := fa (A.J x)
    change ‖matR G (A.J.symm (A.J x))‖ ≤ _ at r
    rwa [A.J.symm_apply_apply] at r
  refine ⟨max a (2*c*a^2),le_max_of_le_left ha.le,?_,
    fun x => (b x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))⟩
  intro x y
  have d : ‖matR G ⁅x,y⁆‖ ≤ ‖matR G x‖*‖matR G y‖ + ‖matR G y‖*‖matR G x‖ :=
    (norm_sub_le ..).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))
  have cxy (x y) := mul_le_mul (b x) (b y) (norm_nonneg _) (by positivity)
  rw [← p]
  refine (pc _).trans ((mul_le_mul_of_nonneg_left
    (d.trans (add_le_add (cxy x y) (cxy y x))) hc.le).trans ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)) (norm_nonneg _))
  exact le_of_eq (by ring)

variable (b : LieFrame G ι) (A : AtHodge h)

def move (g : G.pts ℝ) := adR g.val⁻¹ ((G.pts ℝ).inv_mem g.property)

def normMap (g : G.pts ℝ) := (move g).toLinearEquiv.trans A.J

def Shortest (size : G.pts ℝ → ℝ) : Prop :=
  Continuous size ∧ (∀ x, 0 < size x) ∧
    ∀ g, (∃ v ∈ b.grid, v ≠ 0 ∧ ‖A.J (move g v)‖ = size g) ∧
      (∀ v ∈ b.grid, v ≠ 0 → size g ≤ ‖A.J (move g v)‖)

lemma move_norm_cont (v : RealLie G) :
    Continuous (fun g : G.pts ℝ => normMap A g v) := by
  obtain ⟨P,hP⟩ := A.extend
  refine (P.continuous.comp (continuous_subtype_val.comp
    ((cont_ad v.val).comp (continuous_subtype_val.inv)))).congr ?_
  exact fun g => hP (move g v)

theorem shortest_exists (nc : ¬ G.CompactType) : ∃ size, Shortest b A size := by
  have := b.index_nonempty nc
  apply moving_min (normMap A) (move_norm_cont A)
  · intro x v
    let F := ((normMap A x).toLinearMap.comp A.J.symm.toLinearMap).toContinuousLinearMap
    refine (F.continuous.comp ((move_norm_cont A (A.J.symm v)).comp continuous_inv)).congr ?_
    intro g
    change normMap A x (A.J.symm (A.J _)) = normMap A x _
    rw [A.J.symm_apply_apply]
    apply congrArg (normMap A x)
    apply Subtype.ext
    change G.ad (g.val⁻¹)⁻¹ (A.J.symm v).val =
      G.ad (g.val⁻¹)⁻¹ (A.J.symm v).val
    rfl
  · intro g
    let L := b.moved A (move g)
    have : DiscreteTopology L := by unfold L LieFrame.moved; infer_instance
    let i := Classical.arbitrary ι
    have w := (b.mem_moved A (move g) _).mpr (b.point i)
    have ne : normMap A g (b.e i) ≠ 0 := by simpa using b.e.ne_zero i
    obtain ⟨v,hv,nv,ine⟩ := shortest_mem L w ne
    obtain ⟨v,rfl⟩ := (normMap A g).surjective v
    exact ⟨v,(b.mem_moved A _ _).mp hv,fun e => nv (by rw [e,map_zero]),fun y hy ny =>
      ine _ ((b.mem_moved A _ _).mpr hy) (by simpa using ny)⟩

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.shortest_exists
