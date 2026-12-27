import JSP1045.PrymArithmeticMatch

/-! Pointwise scalar comparison for a subquotient. Only the
arithmetic element being tested must preserve the two spaces.
The geometric centralizer is computed before any finite cover. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
local notation "K" => ℚ_[2]
local notation "Loops" => Path.Homotopic.Quotient

attribute [local instance] etaleAnFacts

theorem conjugate_sail {H : Hall} {s : H.Mark} (inj : Injective (H.eval s))
    (r : H.Route (H.loc s) (H.loc s)) (q : Loops (H.loc s) (H.loc s)) :
    r⁻¹ * H.sail q * r ∈ closure (Set.range (H.sail (x := H.loc s) (y := H.loc s))) := by
  have h := commutator (H := H) (x := H.loc s) inj r.symm q.symm
  let f (u : H.Route (H.loc s) (H.loc s)) := u * H.sail q
  have c : Continuous f := continuous_id.mul continuous_const
  have t : Set.MapsTo f (Set.range (H.sail (x := H.loc s) (y := H.loc s)))
      (Set.range (H.sail (x := H.loc s) (y := H.loc s))) := by
    rintro _ ⟨p,rfl⟩
    exact ⟨q.trans p,H.sail_trans ..⟩
  have e := t.closure c h
  have inv : H.sail q.symm = (H.sail q)⁻¹ := Arch.path_symm H.seat q
  change r⁻¹ * ((H.sail q.symm)⁻¹ * ((r⁻¹)⁻¹ * H.sail q.symm)) * H.sail q ∈ _ at e
  simpa only [inv,inv_inv,mul_assoc,inv_mul_cancel,mul_one] using e

namespace SliceAction
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : Submodule K (m → K)) (β : Matrix n m K)

omit [DecidableEq m] [DecidableEq n] [Fintype n] in
private lemma descended (T : Matrix m m K)
    (epi : ∀ w, ∃ v ∈ D, β *ᵥ v = w)
    (stable : ∀ v ∈ D, β *ᵥ v = 0 → β *ᵥ T *ᵥ v = 0) :
    ∃ L : (n → K) →ₗ[K] (n → K), ∀ v ∈ D, L (β *ᵥ v) = β *ᵥ T *ᵥ v := by
  let p := β.mulVecLin.comp D.subtype
  have sur : Surjective p := fun w => by
    obtain ⟨v,hv,e⟩ := epi w
    exact ⟨⟨v,hv⟩,e⟩
  obtain ⟨g,h⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have hg : RightInverse g p := LinearMap.ext_iff.mp h
  refine ⟨β.mulVecLin.comp (T.mulVecLin.comp (D.subtype.comp g)),fun v hv => ?_⟩
  let x := g (β *ᵥ v)
  have e := stable (x.val - v) (D.sub_mem x.prop hv) (by
    rw [mulVec_sub,show β *ᵥ x.val = β *ᵥ v from hg _,sub_self])
  rw [mulVec_sub,mulVec_sub] at e
  exact sub_eq_zero.mp e

variable {H : Hall} {s : H.Mark} (X : ArithmeticSystem 2 H n)
    (A : H.Route (H.loc s) (H.loc s) →* GL m K)

def compatible (r : H.Route (H.loc s) (H.loc s)) : Prop :=
  ∀ v ∈ D, (A r).val *ᵥ v ∈ D ∧
    β *ᵥ (A r).val *ᵥ v = (X.tr s s r).val *ᵥ β *ᵥ v

lemma conjugate (inj : Injective (H.eval s)) (hc : Continuous A)
    (geom : ∀ q : Loops (H.loc s) (H.loc s), compatible D β X A (H.sail q))
    (r : H.Route (H.loc s) (H.loc s)) (q : Loops (H.loc s) (H.loc s)) :
    compatible D β X A (r⁻¹ * H.sail q * r) := by
  intro v hv
  have t : Continuous (fun a => (A a).val *ᵥ v) :=
    (Units.continuous_val.comp hc).matrix_mulVec continuous_const
  have c := (D.closed_of_finiteDimensional.preimage t).inter
    (isClosed_eq ((continuous_const (y := β)).matrix_mulVec t)
      ((Units.continuous_val.comp (X.continuous_tr s s)).matrix_mulVec
        (continuous_const (y := β *ᵥ v))))
  refine closure_minimal ?_ c (conjugate_sail inj r q)
  rintro _ ⟨p,rfl⟩
  exact geom p v hv

theorem local_eq (inj : Injective (H.eval s)) (hc : Continuous A)
    (sc : Scalars K (sailAction X s)) (epi : ∀ w, ∃ v ∈ D, β *ᵥ v = w)
    (geom : ∀ q : Loops (H.loc s) (H.loc s), compatible D β X A (H.sail q))
    (r : H.Route (H.loc s) (H.loc s))
    (stable : ∀ v ∈ D, (A r).val *ᵥ v ∈ D)
    (kernel : ∀ v ∈ D, β *ᵥ v = 0 → β *ᵥ (A r).val *ᵥ v = 0)
    (marked : ∃ v ∈ D, β *ᵥ v ≠ 0 ∧ (A r).val *ᵥ v = v ∧
      (X.tr s s r).val *ᵥ β *ᵥ v = β *ᵥ v) :
    compatible D β X A r := by
  obtain ⟨L,h⟩ := descended D β (A r).val epi kernel
  let P := X.tr s s r
  let U := L.comp P⁻¹.val.mulVecLin
  have act (v) (hv : v ∈ D) : U (P.val *ᵥ β *ᵥ v) = β *ᵥ (A r).val *ᵥ v := by
    change L (P⁻¹.val *ᵥ P.val *ᵥ β *ᵥ v) = _
    rw [mulVec_mulVec,Units.inv_mul,one_mulVec,h v hv]
  have comm (q w) : U (sailAction X s q w) = sailAction X s q (U w) := by
    obtain ⟨y,rfl⟩ := mulVec_surjective_iff_isUnit.mpr P.isUnit w
    obtain ⟨v,hv,rfl⟩ := epi y
    let u := r⁻¹ * H.sail q * r
    obtain ⟨mem,e⟩ := conjugate D β X A inj hc geom r q v hv
    have p : X.tr s s u = P⁻¹ * X.tr s s (H.sail q) * P := by
      unfold u
      rw [Site.FPath.mul_def,Site.FPath.mul_def,X.tr_trans s s s,X.tr_trans s s s]
      rw [show r⁻¹ = r.symm from rfl,X.tr_symm]
    have ex : (X.tr s s (H.sail q)).val *ᵥ P.val *ᵥ β *ᵥ v =
        P.val *ᵥ β *ᵥ (A u).val *ᵥ v := by
      change β *ᵥ (A u).val *ᵥ v = (X.tr s s u).val *ᵥ β *ᵥ v at e
      have ep : P * X.tr s s u = X.tr s s (H.sail q) * P := by
        rw [p,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
      rw [e,mulVec_mulVec _ P.val (X.tr s s u).val,← Units.val_mul,ep,Units.val_mul,← mulVec_mulVec]
    have ax : (A r).val *ᵥ (A u).val *ᵥ v =
        (A (H.sail q)).val *ᵥ (A r).val *ᵥ v := by
      rw [mulVec_mulVec,mulVec_mulVec,← Units.val_mul,← Units.val_mul,← map_mul,← map_mul]
      simp only [u,← mul_assoc,mul_inv_cancel,one_mul]
    change U ((X.tr s s (H.sail q)).val *ᵥ P.val *ᵥ β *ᵥ v) =
      (X.tr s s (H.sail q)).val *ᵥ U (P.val *ᵥ β *ᵥ v)
    rw [ex,act _ mem,act v hv,ax]
    exact (geom q _ (stable v hv)).2
  obtain ⟨c,scalar⟩ := sc U comm
  obtain ⟨v,hv,ne,f,g⟩ := marked
  have e := scalar (P.val *ᵥ β *ᵥ v)
  change P.val *ᵥ β *ᵥ v = β *ᵥ v at g
  rw [act v hv,f,g] at e
  have ec : c = 1 := smul_left_injective K ne (e.symm.trans (one_smul K _).symm)
  intro w hw
  exact ⟨stable w hw,(act w hw).symm.trans (by rw [scalar,ec,one_smul])⟩

end SliceAction
end JSP1045.Prym
#print axioms JSP1045.Prym.SliceAction.local_eq
