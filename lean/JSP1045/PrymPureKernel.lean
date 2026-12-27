import JSP1045.PrymPureIntegral
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.HodgeOperators

/-! The kernel of a panel endomorphism in prescribed split Betti
coordinates, with a free kernel on the de Rham side. -/
noncomputable section
namespace JSP1045.Prym.Pure
open Matrix Module Function
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems

variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {H : Hall} {X : Panel 2 H n}

lemma kernel_frame {R : Type} [CommRing R] [IsNoetherianRing R] [Nontrivial R]
    (T : Matrix n n R) (spl : ∃ U, T * U * T = T)
    [Module.Free R T.mulVecLin.ker] :
    ∃ (k : ℕ) (M : Matrix n (Fin k) R) (L : Matrix (Fin k) n R),
      L * M = 1 ∧ T * M = 0 ∧ ∀ σ : R →+* ℂ,
      (M.map σ).mulVecLin.range = (T.map σ).mulVecLin.ker := by
  obtain ⟨U,hU⟩ := spl
  let P := (1 : Matrix n n R) - U * T
  have he : T * P = 0 := by rw [show P = 1 - U*T from rfl,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hU,sub_self]
  have m := (mat_range_le_ker T P).mpr he
  let b := Module.finBasis R T.mulVecLin.ker
  let i := T.mulVecLin.ker.subtype.comp b.equivFun.symm.toLinearMap
  let l := b.equivFun.toLinearMap.comp (P.mulVecLin.codRestrict _ (fun x => m ⟨x,rfl⟩))
  let M := LinearMap.toMatrix' i
  let L := LinearMap.toMatrix' l
  have e : M.mulVecLin.range = T.mulVecLin.ker := by
    change (Matrix.toLin' (LinearMap.toMatrix' i)).range = _
    rw [Matrix.toLin'_toMatrix']
    exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      b.equivFun.symm.surjective)).trans (Submodule.range_subtype _)
  have z := (mat_range_le_ker T M).mp e.le
  have r : M * L = P := by
    apply mulVec_injective
    ext x j
    rw [← mulVec_mulVec]
    unfold M L
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
    exact congrFun (congrArg Subtype.val (b.equivFun.symm_apply_apply _)) j
  have a : Injective M.mulVec := by
    have h : Injective i := Subtype.val_injective.comp b.equivFun.symm.injective
    exact fun x y e => h (by simpa only [M,LinearMap.toMatrix'_mulVec] using e)
  refine ⟨_,M,L,mat_cancel_left a ?_,z,fun σ => ?_⟩
  · rw [← Matrix.mul_assoc,r,Matrix.mul_one]
    unfold P
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,z,Matrix.mul_zero,sub_zero]
  · refine le_antisymm ((mat_range_le_ker _ _).mpr ?_) ?_
    · rw [← Matrix.map_mul,z]; simp
    intro x hx
    refine ⟨L.map σ *ᵥ x,?_⟩
    rw [mulVecLin_apply,mulVec_mulVec,← Matrix.map_mul,r]
    have p : P.map σ = 1 - U.map σ * T.map σ := by
      unfold P
      rw [← Matrix.map_mul]
      ext; simp only [Matrix.map_apply,Matrix.sub_apply,map_sub,Matrix.one_apply];split <;> simp
    rw [p,sub_mulVec,Matrix.one_mulVec,← mulVec_mulVec,show T.map σ *ᵥ x = 0 from hx,mulVec_zero,sub_zero]

local notation "η" => algebraMap ℚ ℂ

lemma lift_period {A : Matrix n m ℂ} (h : Injective A.mulVec)
    (P : GL n ℂ) {M : Matrix n m ℂ} (hm : Injective M.mulVec)
    (le : (P.val * M).mulVecLin.range ≤ A.mulVecLin.range) :
    ∃ Q : GL m ℂ, P.val * M = A * Q.val := by
  obtain ⟨B,e⟩ := mat_range_lift le
  have i : Injective (A * B).mulVec := e.symm ▸ minj_mul (minj_gl P) hm
  have u := Matrix.mulVec_injective_iff_isUnit.mp (minj_of_mul i)
  exact ⟨u.unit,e.symm⟩

lemma sub_frame (T : X.Map X) (B : Matrix n m ℚ) (M : Matrix n m H.A)
    (hb : Injective B.mulVec) (eb : B.mulVecLin.range = T.β.mulVecLin.ker)
    (hm : ∀ s, Injective (M.map (H.eval s)).mulVec) (em : T.dR * M = 0) :
    ∃ (Y : Panel 2 H m) (f : Y.Map X), f.β = B ∧ f.dR = M := by
  have sec : (B.map η).mulVecLin.range = (T.β.map η).mulVecLin.ker :=
    (mat_exact_iff.mp ((mat_exact_scalar η _ _).mpr (mat_exact_iff.mpr eb.symm))).symm
  have sub : X.toHodgeSystem.IsSub (B.map η).mulVecLin.range := by
    rw [sec]
    exact T.toMap.ker
  obtain ⟨Y,i,hi⟩ := sub.lift_mono hb
  have inj := (B.injective_mulVec_map_iff η).mpr hb
  have le (s) : ((X.P s).val * M.map (H.eval s)).mulVecLin.range ≤ (B.map η).mulVecLin.range := by
    rw [sec,mat_range_le_ker,← Matrix.mul_assoc,← T.comm,Matrix.mul_assoc,← Matrix.map_mul,em]
    simp
  choose Q hQ using fun s => lift_period inj (X.P s) (hm s) (le s)
  have shift (s t) (e : H.loc s = H.loc t) :
      Q t = GeneralLinearGroup.map η (Y.shift s t e) * Q s := by
    apply Units.ext
    apply mat_cancel_left inj
    have b := i.shift_intertwines s t e
    rw [hi] at b
    have ef : H.eval t = H.eval s := congrArg Sol.toRingHom e.symm
    rw [← hQ,X.P_eq s t e,ef,Units.val_mul,Units.val_mul]
    change (X.shift s t e).val.map η * (X.P s).val * _ =
      B.map η * ((Y.shift s t e).val.map η * _)
    rw [Matrix.mul_assoc,hQ,← Matrix.mul_assoc,← Matrix.map_mul,b,Matrix.map_mul,Matrix.mul_assoc]
  exact ⟨⟨Y,Q,shift⟩,⟨i,M,fun s => by rw [hi]; exact hQ s⟩,hi,rfl⟩

lemma rank_inj {K : Type} [Field K] {B : Matrix n m K} (h : Injective B.mulVec) :
    B.rank = Fintype.card m := by
  change Module.finrank K B.mulVecLin.range = _
  rw [LinearMap.finrank_range_of_inj (show Injective B.mulVecLin from h),Module.finrank_pi]

local notation "ζ" => algebraMap ℤ ℚ

theorem integral_kernel [Clarity] (T : X.Map X) [Module.Free H.A T.dR.mulVecLin.ker]
    (i : X.Integral) (b : X.BettiIntegral) :
    ∃ (k : ℕ) (Y : Panel 2 H (Fin k)) (f : Y.Map X), f.Mono ∧
      (Matrix.toLin' f.β).range = (Matrix.toLin' T.β).ker ∧ Y.Integral ∧ Y.BettiIntegral := by
  obtain ⟨k,B,C,e,r⟩ := rational_kernel T.β
  have hb : Injective (B.map ζ).mulVec :=
    minj_of_leftInverse (C := C.map ζ) (by rw [← Matrix.map_mul,e]; simp)
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E _
  obtain ⟨l,M,L,h,z,w⟩ := kernel_frame T.dR T.rankFacts.splits
  have hm (s) : Injective (M.map (H.eval s)).mulVec :=
    minj_of_leftInverse (C := L.map (H.eval s)) (by rw [← Matrix.map_mul,h]; simp)
  have ekl : k = l := by
    have a := ((mat_exact_rank _ _).mp (mat_exact_iff.mpr r.symm)).2
    have c := ((mat_exact_rank _ _).mp (mat_exact_iff.mpr (w (H.eval H.zero)).symm)).2
    rw [rank_inj hb,Fintype.card_fin] at a
    rw [rank_inj (hm _),Fintype.card_fin,T.rankFacts.rank] at c
    exact Nat.add_left_cancel (a.trans c.symm)
  subst l
  obtain ⟨Y,f,fb,fd⟩ := sub_frame T _ _ hb r hm z
  exact ⟨k,Y,f,show Injective f.β.mulVec by rw [fb]; exact hb,
    by rw [fb]; exact r,integral_sub f e fb i,betti_sub f e fb b⟩

end JSP1045.Prym.Pure
#print axioms JSP1045.Prym.Pure.integral_kernel
