import JSP1045.PrymTwistReturn
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FiberRepresentation
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-! A local arithmetic action on a single marked fiber with prescribed
Betti restriction determines a system. The test point can be generic
even when the distinguished mark has been fixed in advance. -/
noncomputable section
namespace JSP1045.Prym
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Site.FPath
local notation "K" => ℚ_[2]
local notation "Loops" => Path.Homotopic.Quotient

variable {H : Hall} {s : H.Mark} {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

attribute [local instance] etaleAnFacts

private lemma recenter (s : H.Mark) :
    ∃ c : H.Anchor →* H.Route (H.loc s) (H.loc s), Continuous c ∧
      (∀ r, c (H.moor s s r) = r) ∧
      (∀ q, ∃ p, c (H.sail q) = H.sail p) ∧
      ∀ r, H.moor s s (c r) = r := by
  let a := H.rope s
  let c : H.Anchor →* H.Route (H.loc s) (H.loc s) := {
    toFun := fun r => (a.symm.trans r).trans a
    map_one' := by rw [show (1 : H.Anchor) = .refl _ from rfl,trans_refl,symm_trans]; rfl
    map_mul' := fun r t => by
      simp only [mul_def,trans_assoc]
      rw [← trans_assoc a,trans_symm,refl_trans]
  }
  have hc : Continuous c := continuous_trans.comp
    ((continuous_trans.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  refine ⟨c,hc,?_,?_,?_⟩
  · intro r
    change (a.symm.trans ((a.trans r).trans a.symm)).trans a = r
    rw [trans_assoc,trans_assoc,trans_assoc,symm_trans,trans_refl,
      ← trans_assoc,symm_trans,refl_trans]
  · intro q
    have inv {x y : H.Pt} (p : Loops x y) : (H.sail p).symm = H.sail p.symm :=
      (Arch.path_symm H.seat p).symm
    change ∃ p, (a.symm.trans (H.sail q)).trans a = H.sail p
    simp only [a,Hall.rope,inv,← H.sail_trans]
    exact ⟨_,rfl⟩
  · intro r
    change (a.trans ((a.symm.trans r).trans a)).trans a.symm = r
    rw [trans_assoc,trans_assoc,trans_assoc,trans_symm,trans_refl,
      ← trans_assoc,trans_symm,refl_trans]

set_option maxHeartbeats 440000 in
theorem arithmetic_at (X : ArithmeticSystem 2 H n)
    (A : H.Route (H.loc s) (H.loc s) →* GL n K) (cont : Continuous A)
    (geom : ∀ q : Loops (H.loc s) (H.loc s), A (H.sail q) = X.tr s s (H.sail q)) :
    ∃ Y : ArithmeticSystem 2 H n, (∀ r, Y.tr s s r = A r) ∧
      ∀ q, X.betti s s q = Y.betti s s q := by
  obtain ⟨c,hc,l,an,r⟩ := recenter s
  have h (q : Loops (H.loc H.zero) (H.loc H.zero)) :
      (A.comp c) (H.sail q) =
        GeneralLinearGroup.map (algebraMap ℚ K) (X.betti H.zero H.zero q) := by
    obtain ⟨p,hp⟩ := an q
    rw [MonoidHom.comp_apply,hp,geom,← hp,X.map_betti,
      ← X.onAnchor_moor,r]
    rfl
  obtain ⟨Y,⟨hY,_⟩,_⟩ := ArithmeticSystem.of_monodromy _ _ (cont.comp hc) h
  have e (r) : Y.tr s s r = A r := by
    rw [← Y.onAnchor_moor,hY,MonoidHom.comp_apply,l]
  refine ⟨Y,e,fun q => ?_⟩
  have hinj : Injective (GeneralLinearGroup.map (n := n) (algebraMap ℚ K)) :=
    Units.map_injective (Matrix.map_injective (algebraMap ℚ K).injective)
  apply hinj
  exact (X.map_betti _ _ _).trans (((e _).trans (geom q)).symm.trans (Y.map_betti _ _ _).symm)

theorem subaction {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    (A : G →* GL m K) (cont : Continuous A)
    (i : Matrix m n K) (hi : Injective i.mulVec)
    (stable : ∀ r v, (A r).val *ᵥ i *ᵥ v ∈ Set.range i.mulVec) :
    ∃ B : G →* GL n K, Continuous B ∧ ∀ r, i * (B r).val = (A r).val * i := by
  obtain ⟨j,hj⟩ := Groups.minj_iff_leftInverse.mp hi
  let b (r : G) := j * (A r).val * i
  have e (r : G) : i * b r = (A r).val * i := by
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨w,hw⟩ := stable r v
    unfold b
    rw [← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      ← hw,mulVec_mulVec _ j,hj,one_mulVec]
  let B : G →* Matrix n n K := {
    toFun := b
    map_one' := by simp only [b,map_one,Units.val_one,Matrix.mul_one,hj]
    map_mul' := fun r t => by
      change j * (A (r*t)).val * i = j * (A r).val * i * b t
      rw [map_mul,Units.val_mul,Matrix.mul_assoc _ i,e]
      simp only [Matrix.mul_assoc]
  }
  have hc : Continuous B :=
    (continuous_const.matrix_mul (Units.continuous_val.comp cont)).matrix_mul continuous_const
  exact ⟨B.toHomUnits,Units.continuous_iff.mpr ⟨hc,hc.comp continuous_inv⟩,e⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.arithmetic_at
#print axioms JSP1045.Prym.subaction
