import JSP1045.MarkFrobPure
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Etale
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Specialization
import OAI.NumberTheory.Transcendence.Deep.Et.SchPairDescent

/-! Good reduction comparison. A geometric Frobenius on the residue
field differs from the relative Frobenius by an absolute Frobenius,
which pulls back identically on all finite étale coefficient groups. -/
noncomputable section
set_option maxHeartbeats 22000
namespace JSP1045.FrobWeight
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Deep PeriodRelations CycleClass
  EffectivePlaces FinitePlaces.EtaleRealization

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

lemma absolute_frobenius (X : Scheme.{0}) (p : ℕ) [Fact p.Prime]
    (h : (p : Γ(X, ⊤)) = 0) (n ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ) :
    Et.pullTower ℓ i (X.iterateFrobenius p h n) = ATower.Hom.id _ := by
  refine ATower.Hom.ext fun k z => ?_
  exact DFunLike.congr_fun (Et.pullH_iterateFrobenius (ZMod (ℓ^k)) X p h n i) z

section
variable {X A B : Scheme.{0}} {u : A ⟶ X} {v : B ⟶ X}
    {α : A ⟶ A} {F : B ⟶ B} {i : ℤ}

lemma transport_special (G : X ⟶ X) (h : (p : Γ(B, ⊤)) = 0) (n : ℕ)
    (e : α ≫ u = u ≫ G)
    (d : F ≫ v = B.iterateFrobenius p h n ≫ v ≫ G)
    (hu : Function.Bijective (Et.pullQ ℓ i u))
    (hv : Function.Bijective (Et.pullQ ℓ i v)) :
    ∃ t : Et.cohomQ A ℓ i ≃ₗ[ℚ_[ℓ]] Et.cohomQ B ℓ i,
      ∀ y, t (Et.pullQ ℓ i α y) = Et.pullQ ℓ i F (t y) := by
  let a := LinearEquiv.ofBijective _ hu
  let b := LinearEquiv.ofBijective _ hv
  have he := congrArg (Et.pullTower ℓ i) e
  have hd := congrArg (Et.pullTower ℓ i) d
  rw [Et.pullTower_comp,Et.pullTower_comp] at he
  rw [Et.pullTower_comp,Et.pullTower_comp,Et.pullTower_comp,
    absolute_frobenius,ATower.Hom.id_comp] at hd
  have e1 := congrArg ATower.Hom.rat he
  have e2 := congrArg ATower.Hom.rat hd
  rw [ATower.Hom.comp_rat,ATower.Hom.comp_rat] at e1 e2
  refine ⟨a.symm.trans b,fun y => ?_⟩
  obtain ⟨z,rfl⟩ := a.surjective y
  have k : Et.pullQ ℓ i α (a z) = a (Et.pullQ ℓ i G z) := DFunLike.congr_fun e1 z
  rw [k,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact (DFunLike.congr_fun e2 z).symm

end

variable {R k L : Type} [CommRing R] [Field k] [Field L] [IsAlgClosed L]
  {j : R →+* k} {w : R →+* L} [IsLocalHom w] {n : ℕ}
  {X : SchFT R} {A : SchFT k} {B : SchFT L}

theorem good_reduction [SmoothGeneric] [EtProperBaseChange.{0}]
    [Smooth X.π] [IsProper X.π] (hj : IsVal p j) (hl : ℓ ≠ p)
    (a : SFT.Cart (Sp.map j) A X) (b : SFT.Cart (Sp.map w) B X)
    (hB : SP B) (pur : (etaleQ L ℓ).PureFrob p)
    {F : B ⟶ B} (hn : 0 < n) (hf : IsFrob p n F)
    (h : (p : Γ(B.X, ⊤)) = 0) (G : X.X ⟶ X.X) (α : A.X ⟶ A.X)
    (e : α ≫ a.hom = a.hom ≫ G)
    (d : F.hom ≫ b.hom = B.X.iterateFrobenius p h n ≫ b.hom ≫ G) (i : ℤ) :
    PureAction (p^n) i (Et.pullQ ℓ i α) := by
  obtain ⟨t,ht⟩ := transport_special G h n e d (hj.genericQ a.pb hl i) (hj.specialQ b.pb ℓ i)
  intro _
  exact pure_from_reduction pur hB hn hf t ht

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.good_reduction
