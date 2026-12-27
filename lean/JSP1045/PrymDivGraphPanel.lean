import JSP1045.PrymPureKernel
import JSP1045.PrymRayShrink

/-! A graph stable under the arithmetic action on one mark yields a
common panel, given the Hodge condition and algebraic de Rham columns.
The arithmetic action and the period matrices in the middle are derived. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems Arith.Local
local notation "K" => ℚ_[2]
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {H : Hall} {n m k : Type} [Fintype n] [Fintype m] [Fintype k]
    [DecidableEq n] [DecidableEq m] [DecidableEq k]

private lemma closed_tr (X : Panel 2 H m) (s u v : H.Mark) (p : H.Route (H.loc u) (H.loc v)) :
    X.tr s s (Ray.close s p) = X.tr u v p := by
  rw [Ray.close,X.tr_trans s v s,X.tr_trans s u v]
  simp only [Ray.track,X.tr_sail,one_mul,mul_one]

theorem stable (X : Panel 2 H m) (Y : Panel 2 H n)
    (i : Matrix m k ℚ) (j : Matrix n k ℚ) (hi : Injective i.mulVec)
    (s : H.Mark)
    (ar : ∀ (p : H.Route (H.loc s) (H.loc s)) (x : k → K), ∃ y,
      i.map ρ *ᵥ y = (X.tr s s p).val *ᵥ (i.map ρ *ᵥ x) ∧
      j.map ρ *ᵥ y = (Y.tr s s p).val *ᵥ (j.map ρ *ᵥ x))
    (u v : H.Mark) (p : H.Route (H.loc u) (H.loc v)) :
    MatStable (((X.sum Y).tr u v p).val.map (stdEmb 2))
      ((fromRows i j).map η).mulVecLin.range := by
  have move := ar (Ray.close s p)
  rw [closed_tr,closed_tr] at move
  have h : ((X.tr u v p).val * i.map ρ).mulVecLin.range ≤ (i.map ρ).mulVecLin.range := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,a,_⟩ := move x
    exact ⟨y,a.trans (mulVec_mulVec ..)⟩
  obtain ⟨M,e⟩ := mat_range_lift h
  have b : j.map ρ * M = (Y.tr u v p).val * j.map ρ := by
    apply Matrix.mulVec_injective
    funext x
    obtain ⟨y,a,g⟩ := move x
    have hx : M *ᵥ x = y :=
      ((Matrix.injective_mulVec_map_iff i ρ).mpr hi) (by rw [mulVec_mulVec,e,← mulVec_mulVec,a])
    rw [← mulVec_mulVec,hx,g,mulVec_mulVec]
  have f : (fromRows i j).map ρ * M = ((X.sum Y).tr u v p).val * (fromRows i j).map ρ :=
    by
      have t : (fromRows i j).map ρ = fromRows (i.map ρ) (j.map ρ) := by
        ext a z; cases a <;> rfl
      rw [t]
      exact msq_fromRows e b
  rw [Subsingleton.elim (algebraMap ℚ ℂ) ((stdEmb 2).comp (algebraMap ℚ K))]
  exact matStable_range (msq_map (stdEmb 2) f)

theorem realize {X : Panel 2 H m} (B : Matrix m k ℚ) (M : Matrix m k H.A)
    (hb : Injective B.mulVec) (sub : X.toHodgeSystem.IsSub (B.map η).mulVecLin.range)
    (hm : ∀ s, Injective (M.map (H.eval s)).mulVec)
    (em : ∀ s, ((X.P s).val * M.map (H.eval s)).mulVecLin.range ≤ (B.map η).mulVecLin.range) :
    ∃ (Z : Panel 2 H k) (f : Z.Map X), f.β = B ∧ f.dR = M := by
  obtain ⟨Y,i,hi⟩ := sub.lift_mono hb
  have inj := (B.injective_mulVec_map_iff η).mpr hb
  choose Q hQ using fun s => Pure.lift_period inj (X.P s) (hm s) (em s)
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

theorem panel (X : Panel 2 H m) (Y : Panel 2 H n)
    (i : Matrix m k ℚ) (j : Matrix n k ℚ) (hi : Injective i.mulVec) (hj : Surjective j.mulVec)
    (s : H.Mark)
    (ar : ∀ (p : H.Route (H.loc s) (H.loc s)) (x : k → K), ∃ y,
      i.map ρ *ᵥ y = (X.tr s s p).val *ᵥ (i.map ρ *ᵥ x) ∧
      j.map ρ *ᵥ y = (Y.tr s s p).val *ᵥ (j.map ρ *ᵥ x))
    (hodge : ∀ t, ((X.sum Y).fiber t).IsSub ((fromRows i j).map η).mulVecLin.range)
    (M : Matrix (m ⊕ n) k H.A) (hm : ∀ t, Injective (M.map (H.eval t)).mulVec)
    (em : ∀ t, (((X.sum Y).P t).val * M.map (H.eval t)).mulVecLin.range ≤
      ((fromRows i j).map η).mulVecLin.range) :
    ∃ (Z : Panel 2 H k) (a : Z.Map X) (c : Z.Map Y),
      a.Mono ∧ c.Epi ∧ a.β = i ∧ c.β = j := by
  have sub : (X.sum Y).toHodgeSystem.IsSub ((fromRows i j).map η).mulVecLin.range :=
    ⟨hodge,stable X Y i j hi s ar⟩
  have hb : Injective (fromRows i j).mulVec :=
    minj_of_mul (A := matFst m n ℚ) (by rwa [matFst_mul_rows])
  obtain ⟨Z,f,hf,_⟩ := realize _ M hb sub hm em
  let a := (Panel.Map.fst X Y).comp f
  let c := (Panel.Map.snd X Y).comp f
  have ha : a.β = i := by unfold a; rw [Panel.Map.comp_β,Panel.Map.fst_β,hf,matFst_mul_rows]
  have hc : c.β = j := by unfold c; rw [Panel.Map.comp_β,Panel.Map.snd_β,hf,matSnd_mul_rows]
  exact ⟨Z,a,c,by change Injective a.β.mulVec; rwa [ha],by change Surjective c.β.mulVec; rwa [hc],ha,hc⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.stable
#print axioms JSP1045.Prym.Graph.panel
