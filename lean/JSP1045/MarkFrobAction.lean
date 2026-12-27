import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.ConnectingMaps

/-! The matrix of a Galois loop on a marking is the matrix of pullback
by the corresponding scheme automorphism on the geometric fiber. -/
noncomputable section
set_option maxHeartbeats 10000
namespace JSP1045.FrobWeight

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  IteratedPeriods IteratedPeriods.Etale Deep

variable {S : Scheme.{0}} {x : S.GeomPt} {X Y : SFT S}
    {A B : SFT x.idx.sp} {p : ℕ} [Fact p.Prime] {i : ℤ}

abbrev leg (a : SFT.Cart x.hom A X) : (single X).Leg x :=
  ⟨_,Along.singleCart a,Along.isCart_singleCart _⟩

abbrev action (a : SFT.Cart x.hom A X) (g : EtEmbedding x x) (p : ℕ) [Fact p.Prime] (i : ℤ) :=
  Et.pullQ p i (a.act (Sp.map g.hom) g.comm).hom

def ordinaryTower (a : SFT.Cart x.hom A X) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    ((leg a).cell.etTower p i).Hom (Et.tower A.X p i) :=
  singleEtTowerX (SFT.forget x.idx.sp) p i A

lemma tower_bij (a : SFT.Cart x.hom A X) (p : ℕ) [Fact p.Prime] (i : ℤ) (j : ℕ) :
    Function.Bijective ((ordinaryTower a p i).f j) :=
  singleEtTowerX_bijective (SFT.forget x.idx.sp) p i A j

def toOrd (a : SFT.Cart x.hom A X) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    (leg a).cell.ET p i ≃ₗ[ℚ_[p]] Et.cohomQ A.X p i :=
  (ordinaryTower a p i).ratEquiv (tower_bij a p i)

lemma transport_single (a : SFT.Cart x.hom A X) (g : EtEmbedding x x)
    (h : LisseCohomology (single X)) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    (ordinaryTower a p i).comp (h.transportTower p i (leg a) (leg a) g.path) =
      (Et.pullTower p i (a.act (Sp.map g.hom) g.comm).hom).comp (ordinaryTower a p i) := by
  let c := a.act (Sp.map g.hom) g.comm
  have e : (Along.singleCart c).base ≫ (leg a).arrow.base = (leg a).arrow.base := by
    ext i j
    simp [leg,Along.singleCart,comp_f]
    exact (ZArrow.of_comp_of _ _).trans (congrArg FreeAbelianGroup.of (a.act_hom _ g.comm))
  rw [h.transportTower_embedding p i _ _ g (Along.singleCart c) e]
  exact Along.singleEtTowerX_pullEtTower p i _ c.over

lemma single_act (a : SFT.Cart x.hom A X) (g : EtEmbedding x x)
    (h : LisseCohomology (single X)) (z : (leg a).cell.ET p i) :
    toOrd a p i ((h.transportTower p i (leg a) (leg a) g.path).rat z) =
      action a g p i (toOrd a p i z) := by
  have eq := congrArg ATower.Hom.rat (transport_single a g h p i)
  rw [ATower.Hom.comp_rat,ATower.Hom.comp_rat] at eq
  exact DFunLike.congr_fun eq z

section Hall
variable {H : Hall} {s : H.Mark} {n m : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {X Y : SchFT H.A} {A B : SFT (H.port (H.loc s)).idx.sp}
    {b : Marking H n (single X) i} {c : Marking H m (single Y) i}
    {R : ArithmeticSystem p H n}

variable {W : Type 1} [AddCommGroup W] [Module ℚ_[p] W]

omit [Fintype n] [DecidableEq n] in
lemma basis_ordinary [BettiMarkingLaws] (l : (single X).Leg (H.port (H.loc s)))
    (b : Marking H n (single X) i) (e : l.cell.ET p i ≃ₗ[ℚ_[p]] W) :
    FormsBasis ℚ_[p] (e ∘ b.et p s l) := by
  obtain ⟨v,hv,_⟩ := BettiMarkingLaws.basis p b s l
  exact (v.map e).formsBasis.congr fun j => by rw [Basis.map_apply,hv]; rfl

lemma action_ordinary (l : (single X).Leg (H.port (H.loc s)))
    (hr : b.DefinesArithmeticTransport R)
    (g : H.Route (H.loc s) (H.loc s)) (e : l.cell.ET p i ≃ₗ[ℚ_[p]] W)
    (f : Module.End ℚ_[p] W)
    (comm : ∀ x, e ((hr.ready.transportTower p i l l g).rat x) = f (e x)) :
    Expresses (R.tr s s g).val (f ∘ e ∘ b.et p s l) (e ∘ b.et p s l) := by
  have E : Expresses (R.tr s s g).val
      ((hr.ready.transportTower p i l l g).rat ∘ b.et p s l) (b.et p s l) :=
    ⟨hr.tr s s g l l⟩
  exact (E.map e.toLinearMap).congr_left fun _ => comm _

end Hall

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.action_ordinary
