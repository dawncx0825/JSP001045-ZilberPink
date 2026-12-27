import JSP1045.PrymBasedSystem
import JSP1045.PrymInertiaSign

/-! Invariant-cycle comparison on one actual tangential ray. The
anti-invariant kernel is automatically arithmetic by cyclotomic
conjugation and functoriality of the deck involution. The correcting
character is defined even across the omitted principal divisor. -/
noncomputable section
namespace JSP1045.Prym
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
local notation "K" => ℚ_[2]
local notation "Loops" => Path.Homotopic.Quotient

variable [Current] {V H U : Hall} {f : Pass H V} {s : H.Mark}
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {E : Edge H.A U.A} (a : MarkedRay U E (H.loc s).toRingHom)
    (B : ArithmeticSystem 2 U m)

lemma ray_scale (N : Matrix m m K) (inert : (B.tr _ _ a.inertia)⁻¹.val = 1 + N)
    (nil : N * N = 0) (r : H.Route (H.loc s) (H.loc s)) :
    ∃ c : K, c ≠ 0 ∧ (B.tr _ _ (a.up a r)).val * N =
      c • (N * (B.tr _ _ (a.up a r)).val) := by
  have e := CyclotomicConjugation.scales (H := H) (x := H.loc s) (y := H.loc s) a a r B
  rw [inert] at e
  exact ⟨_,((U.chi 2 (a.up a r)).isUnit.map (algebraMap ℤ_[2] K)).ne_zero,
    Inertia.scaled nil e⟩

theorem ray_kernel (hf : f.Principal) (inj : Injective (H.eval s))
    (P : ArithmeticSystem 2 V n) (sc : Scalars K (sailAction P (f.lift s)))
    (N J : Matrix m m K) (inert : (B.tr _ _ a.inertia)⁻¹.val = 1 + N)
    (nil : N * N = 0)
    (deck : ∀ r : H.Route (H.loc s) (H.loc s),
      J * (B.tr _ _ (a.up a r)).val = (B.tr _ _ (a.up a r)).val * J)
    (i : Matrix m n K) (hi : Injective i.mulVec)
    (exactness : ∀ v, v ∈ Set.range i.mulVec ↔ N *ᵥ v = 0 ∧ J *ᵥ v = -v)
    (geom : ∀ q : Loops (H.loc s) (H.loc s),
      i * ((P.pull f).tr s s (H.sail q)).val = (B.tr _ _ (a.up a (H.sail q))).val * i) :
    ∃ D : Factor V, ∀ r : H.Route (H.loc s) (H.loc s),
      i * ((P.pull f).tr s s r).val =
        algebraMap ℤ_[2] K ((D.pull f.toHom).tr r).val • ((B.tr _ _ (a.up a r)).val * i) := by
  let A : H.Route (H.loc s) (H.loc s) →* GL m K := {
    toFun := fun r => B.tr _ _ (a.up a r)
    map_one' := by
      have h : a.up a (Site.FPath.refl _) = .refl _ := E.up_refl a.runs
      exact (congrArg (B.tr _ _) h).trans (B.tr_refl _)
    map_mul' := fun r t => by
      have h : a.up a (t.trans r) = (a.up a t).trans (a.up a r) :=
        E.up_trans a.runs a.runs a.runs _ _
      exact (congrArg (B.tr _ _) h).trans (B.tr_trans _ _ _ _ _)
  }
  have hc : Continuous A :=
    (B.continuous_tr _ _).comp (E.continuous_up a.runs a.runs)
  have stable (r v) : (A r).val *ᵥ i *ᵥ v ∈ Set.range i.mulVec := by
    obtain ⟨nn,jj⟩ := (exactness (i *ᵥ v)).mp ⟨v,rfl⟩
    obtain ⟨c,nz,h⟩ := ray_scale a B N inert nil r
    apply (exactness _).mpr
    change N *ᵥ (B.tr _ _ (a.up a r)).val *ᵥ i *ᵥ v = 0 ∧
      J *ᵥ (B.tr _ _ (a.up a r)).val *ᵥ i *ᵥ v = - _
    constructor
    · apply smul_right_injective _ nz
      dsimp only
      rw [smul_zero,mulVec_mulVec,← smul_mulVec,← h,← mulVec_mulVec,nn,mulVec_zero]
    · rw [mulVec_mulVec,deck,← mulVec_mulVec,jj,mulVec_neg]
      rfl
  obtain ⟨C,cC,eq⟩ := subaction A hc i hi stable
  obtain ⟨j,hj⟩ := Groups.minj_iff_leftInverse.mp hi
  have h (q : Loops (H.loc s) (H.loc s)) :
      C (H.sail q) = (P.pull f).tr s s (H.sail q) := by
    apply Units.ext
    have t := congrArg (fun M : Matrix m n K => j * M) ((eq (H.sail q)).trans (geom q).symm)
    simpa only [← Matrix.mul_assoc,hj,Matrix.one_mul] using t
  obtain ⟨Y,e,b⟩ := arithmetic_at (P.pull f) C cC h
  obtain ⟨D,t⟩ := twist_return hf P Y inj b sc
  refine ⟨D,fun r => ?_⟩
  rw [← t,Factor.system_val,e,Matrix.mul_smul,eq]
  rfl

end JSP1045.Prym
#print axioms JSP1045.Prym.ray_kernel
