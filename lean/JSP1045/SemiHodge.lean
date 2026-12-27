import JSP1045.MarkHodge
import OAI.NumberTheory.Transcendence.Groups.Hodge.ShortOpposed
import OAI.NumberTheory.Transcendence.Groups.Hodge.Sub
import Mathlib.Tactic.Module

/-! Periods of a torus extension in an arbitrary complex Betti frame.
The period and the conjugate projected period determine a vector.
This is the linear argument of OAI's MixedTate.AV.RMHS with the
real spanning and torus hypotheses made explicit for subgroups. -/

noncomputable section
namespace JSP1045

open OAI.NumberTheory.Transcendence.Groups Module

variable {n : Type} {V A E : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup E] [Module ℂ E]

/-- Negative weights of a semiabelian group. -/
def semiW (T : Submodule ℂ E) (i : ℤ) : Submodule ℂ E :=
  if i < -2 then ⊥ else if i < -1 then T else ⊤

theorem semiW_mono (T : Submodule ℂ E) : Monotone (semiW T) := by
  intro i j hij
  unfold semiW
  split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega

/-- Data in fixed coordinates. The toric part need not have a
complement compatible with the periods. -/
structure SemiPeriods (n : Type) [Fintype n]
    (V A : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A] where
  period : (n → ℂ) →ₗ[ℂ] V
  proj : V →ₗ[ℂ] A
  tor : Submodule ℂ (n → ℂ)
  rat : DefinedOver ℚ (SetLike.coe tor)
  tor_image : tor.map period = proj.ker
  real_period : ∀ a : A, ∃ x, star x = x ∧ proj (period x) = a
  dim : Fintype.card n ≤ finrank ℂ V + finrank ℂ A

namespace SemiPeriods

variable [Fintype n] (D : SemiPeriods n V A)

/-- The period conditions on a candidate Betti subspace of a subgroup.
Only the projected periods need to span over the reals. -/
structure SubPeriods (S : Submodule ℂ (n → ℂ)) (L : Submodule ℂ V) : Prop where
  rat : DefinedOver ℚ (SetLike.coe S)
  image : S.map D.period ≤ L
  tor_image : L ⊓ D.proj.ker ≤ (S ⊓ D.tor).map D.period
  real_period : ∀ a ∈ L.map D.proj, ∃ x ∈ S, star x = x ∧ D.proj (D.period x) = a

theorem full : D.SubPeriods ⊤ ⊤ where
  rat := definedOver_sub_top
  image := le_top
  tor_image := by rw [top_inf_eq, top_inf_eq, D.tor_image]
  real_period a _ := by
    obtain ⟨x,hx,ha⟩ := D.real_period a
    exact ⟨x,trivial,hx,ha⟩

def pv : (n → ℂ) →ₗ[ℂ] A := D.proj.comp D.period

theorem tor_zero {x} (hx : x ∈ D.tor) : D.pv x = 0 :=
  LinearMap.mem_ker.mp (D.tor_image.le (Submodule.mem_map_of_mem hx))

theorem tor_star {x} (hx : x ∈ D.tor) : star x ∈ D.tor :=
  D.rat Complex.conjAe.toRingEquiv (.rat _) hx

variable {D} {S : Submodule ℂ (n → ℂ)} {L : Submodule ℂ V}

theorem SubPeriods.star_mem (h : D.SubPeriods S L) {x} (hx : x ∈ S) : star x ∈ S :=
  h.rat Complex.conjAe.toRingEquiv (.rat _) hx

theorem SubPeriods.period_mem (h : D.SubPeriods S L) {x} (hx : x ∈ S) :
    D.period x ∈ L :=
  h.image (Submodule.mem_map_of_mem hx)

theorem SubPeriods.pair (h : D.SubPeriods S L) {a b : A}
    (ha : a ∈ L.map D.proj) (hb : b ∈ L.map D.proj) :
    ∃ x ∈ S, D.pv x = a ∧ D.pv (star x) = b := by
  obtain ⟨u,hu,su,pu⟩ := h.real_period _ ((L.map D.proj).smul_mem ((2 : ℂ)⁻¹) (add_mem ha hb))
  obtain ⟨v,hv,sv,pv⟩ := h.real_period _ ((L.map D.proj).smul_mem Complex.I⁻¹
    ((L.map D.proj).smul_mem ((2 : ℂ)⁻¹) (sub_mem ha hb)))
  change D.pv u = _ at pu
  change D.pv v = _ at pv
  refine ⟨_, add_mem hu (S.smul_mem Complex.I hv), ?_, ?_⟩
  · rw [map_add, map_smul, pu, pv, smul_inv_smul₀ Complex.I_ne_zero]
    module
  · rw [star_add, star_smul, su, sv, map_add, map_smul, pu, pv,
      show star Complex.I = -Complex.I from Complex.conj_I, neg_smul,
      smul_inv_smul₀ Complex.I_ne_zero]
    module

/-- Prescribe both the ordinary period and the conjugate projected period. -/
theorem SubPeriods.lift (h : D.SubPeriods S L) {v : V} {a : A}
    (hv : v ∈ L) (ha : a ∈ L.map D.proj) :
    ∃ x ∈ S, D.period x = v ∧ D.pv (star x) = a := by
  obtain ⟨x,hx,px,sx⟩ := h.pair (Submodule.mem_map_of_mem hv) ha
  have ht : v - D.period x ∈ (S ⊓ D.tor).map D.period := by
    apply h.tor_image
    exact ⟨sub_mem hv (h.period_mem hx), LinearMap.mem_ker.mpr
      (by rw [map_sub, sub_eq_zero]; exact px.symm)⟩
  obtain ⟨t,⟨ts,tt⟩,pt⟩ := ht
  exact ⟨_, add_mem ts hx, by rw [map_add, pt, sub_add_cancel],
    by rw [star_add, map_add, D.tor_zero (D.tor_star tt), sx, zero_add]⟩

theorem SubPeriods.period_eq (h : D.SubPeriods S L) : S.map D.period = L := by
  refine le_antisymm h.image fun x hx => ?_
  obtain ⟨y,hy,he,-⟩ := h.lift hx (zero_mem _)
  exact ⟨y,hy,he⟩

variable (D)

theorem surj : Function.Surjective D.period := by
  intro v
  obtain ⟨x,_,hx,-⟩ := D.full.lift (show v ∈ (⊤ : Submodule ℂ V) from trivial) (zero_mem _)
  exact ⟨x,hx⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ A]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module ℝ A] [IsScalarTower ℝ ℂ A]

def both : (n → ℂ) →ₗ[ℝ] V × A where
  toFun x := (D.period x, D.pv (star x))
  map_add' := by intros; simp
  map_smul' := by intros; simp [star_smul]

theorem bijective_both : Function.Bijective D.both := by
  have := FiniteDimensional.trans ℝ ℂ (V × A)
  have hs : Function.Surjective D.both := by
    rintro ⟨v,a⟩
    obtain ⟨x,-,px⟩ := D.full.lift (show v ∈ (⊤ : Submodule ℂ V) from trivial)
      (show a ∈ (⊤ : Submodule ℂ V).map D.proj from by
        obtain ⟨t,_,pt⟩ := D.real_period a
        exact ⟨_,trivial,pt⟩)
    exact ⟨x,Prod.ext px.1 px.2⟩
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hs,hs⟩
  apply le_antisymm _ (LinearMap.finrank_le_finrank_of_surjective hs)
  rw [← finrank_mul_finrank ℝ ℂ, ← finrank_mul_finrank ℝ ℂ (_ × _),
    finrank_prod, finrank_pi]
  exact Nat.mul_le_mul_left _ D.dim

theorem zero_of_both {x : n → ℂ} (hx : D.period x = 0) (hs : D.pv (star x) = 0) :
    x = 0 :=
  D.bijective_both.1 ((Prod.ext hx hs).trans (map_zero D.both).symm)

variable {D}

/-- If the projected periods of a candidate subgroup span the abelian
directions over the reals, and its toric periods span the kernel, then the
induced filtrations are opposed. This includes the whole space. -/
theorem SubPeriods.opposed (h : D.SubPeriods S L)
    (j : E →ₗ[ℂ] (n → ℂ)) (hi : Function.Injective j) (hr : j.range = S) :
    IsOpposed (fun i => (semiW D.tor i).comap j)
      (fun p => (twoStepF D.period.ker p).comap j)
      (fun p => (conjSub (twoStepF D.period.ker p)).comap j) := by
  have mem (x : E) : j x ∈ S := hr ▸ LinearMap.mem_range_self j x
  have lift {x} (hx : x ∈ S) : ∃ y, j y = x := by
    rw [← hr] at hx
    exact hx
  have hk : j.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
  refine opposed_of_short (fun _ _ h => Submodule.comap_mono (semiW_mono _ h))
    (by simp [semiW,hk]) (by simp [semiW])
    (fun _ _ h => Submodule.comap_mono (twoStepF_anti _ h))
    (by simp [twoStepF,hk]) (by simp [twoStepF])
    (fun _ _ h => Submodule.comap_mono (conjSub.monotone (twoStepF_anti _ h)))
    (by simp [twoStepF,hk]) (by simp [twoStepF]) ?_ ?_
    (by simp [semiW]) (by simp [semiW]) ?_ ?_
  · refine Submodule.disjoint_def.mpr fun x hx px => hi ?_
    rw [map_zero]
    exact D.zero_of_both px (D.tor_zero (D.tor_star hx))
  · refine Submodule.disjoint_def.mpr fun x hx px => hi ?_
    rw [map_zero, ← star_star (j x)]
    have hz : star (j x) = 0 :=
      D.zero_of_both px (by rw [star_star]; exact D.tor_zero hx)
    rw [hz, star_zero]
  · simp only [semiW, twoStepF, show ¬ (-2 : ℤ) < -2 by decide,
      show (-2 : ℤ) < -1 by decide, show ¬ (-1 : ℤ) < -2 by decide,
      show ¬ (-1 : ℤ) < -1 by decide, show ¬ (0 : ℤ) < 0 by decide,
      ite_true, ite_false, Submodule.comap_top, top_inf_eq]
    rintro x ⟨hx,hx'⟩
    obtain ⟨t,ht,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
    have hy' : D.pv (star (j y)) = 0 := by
      have hs : D.pv (star (j (t+y))) = 0 := by
        obtain ⟨r,hr,s,hs,e⟩ := Submodule.mem_sup.mp hx'
        rw [← e, map_add, star_add, map_add, D.tor_zero (D.tor_star hr), zero_add]
        exact (show D.proj (D.period (star (j s))) = 0 from by
          rw [show D.period (star (j s)) = 0 from hs, map_zero])
      rwa [map_add, star_add, map_add, D.tor_zero (D.tor_star ht), zero_add] at hs
    have yz : y = 0 := hi ((D.zero_of_both hy hy').trans (map_zero j).symm)
    rwa [yz,add_zero]
  · simp only [semiW, twoStepF, show ¬ (-2 : ℤ) < -2 by decide,
      show (-2 : ℤ) < -1 by decide, show ¬ (-1 : ℤ) < -2 by decide,
      show ¬ (-1 : ℤ) < -1 by decide, show ¬ (0 : ℤ) < 0 by decide,
      ite_true, ite_false, Submodule.comap_top, top_inf_eq]
    intro x _
    obtain ⟨y,hy,py,sy⟩ := h.lift (zero_mem L)
      (Submodule.mem_map_of_mem (h.period_mem (h.star_mem (mem x))))
    have hl := h.period_mem (h.star_mem (sub_mem (mem x) hy))
    have hz : D.period (star (j x - y)) ∈ (S ⊓ D.tor).map D.period := by
      refine h.tor_image ⟨hl, LinearMap.mem_ker.mpr ?_⟩
      change D.pv _ = 0
      rw [star_sub, map_sub, sy]
      exact sub_self _
    obtain ⟨t,⟨ts,tt⟩,pt⟩ := hz
    obtain ⟨r,hr⟩ := lift (h.star_mem ts)
    obtain ⟨s,hs⟩ := lift hy
    refine Submodule.mem_sup.mpr ⟨r+s,Submodule.mem_sup.mpr ⟨r,?_,s,?_,rfl⟩,
      x-(r+s),?_,add_sub_cancel ..⟩
    · exact Submodule.mem_comap.mpr (hr.symm ▸ D.tor_star tt)
    · exact Submodule.mem_comap.mpr (LinearMap.mem_ker.mpr ((congrArg D.period hs).trans py))
    · change D.period (star (j (x-(r+s)))) = 0
      rw [map_sub, map_add, hr, hs, add_comm, ← sub_sub, star_sub, star_star,
        map_sub, pt, sub_self]

variable [DecidableEq n] (D)

/-- The weight filtration, Hodge filtration, and period map in the chosen
frame. No splitting of the original torus extension is required. -/
def homology : HomologyPeriods n V where
  base := {
    W := semiW D.tor
    F := twoStepF D.period.ker
    defined_W := by
      intro i
      unfold semiW
      split_ifs
      · exact definedOver_sub_bot
      · exact D.rat
      · exact definedOver_sub_top
    opposed := by
      simpa only [Submodule.comap_id] using
        D.full.opposed LinearMap.id Function.injective_id LinearMap.range_id
  }
  period := D.period
  surj := D.surj
  weight := by simp [semiW]
  low := by simp [twoStepF]
  high := by simp [twoStepF]
  middle := by simp [twoStepF]

variable {D}

/-- The induced filtrations on a subgroup are those of a sub-MHS. -/
theorem SubPeriods.isSub (h : D.SubPeriods S L) : D.homology.base.IsSub S :=
  ⟨h.rat, h.opposed S.subtype S.subtype_injective S.range_subtype⟩

theorem SubPeriods.stable (h : D.SubPeriods S L) (t : HT) :
    MatStable (D.homology.base.action t).val S :=
  h.isSub.stable t

end SemiPeriods
end JSP1045

#print axioms JSP1045.SemiPeriods.bijective_both
#print axioms JSP1045.SemiPeriods.homology
#print axioms JSP1045.SemiPeriods.SubPeriods.stable
