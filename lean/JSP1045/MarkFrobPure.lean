import JSP1045.MarkFrobAction
import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Weights

/-! Transfer of the characteristic polynomial from a good reduction
to the matrix of arithmetic transport. -/
noncomputable section
set_option maxHeartbeats 12000
namespace JSP1045.FrobWeight

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  PeriodRelations PeriodRelations.EffectivePlaces PeriodRelations.CycleClass

variable {p : ℕ} [Fact p.Prime] {q : ℕ} {i : ℤ}
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

section Transfer
variable {W : Type 1} [AddCommGroup W] [Module ℚ_[p] W]
    {v : n → W} {f : Module.End ℚ_[p] W} {C : Matrix n n ℚ_[p]}

lemma from_action (b : FormsBasis ℚ_[p] v) (a : Expresses C (f ∘ v) v)
    (pure : ∀ [Module.Finite ℚ_[p] W], PurePoly q i f.charpoly) :
    PurePoly q i C.charpoly := by
  have : Module.Finite ℚ_[p] W := Module.Finite.of_basis b.basis
  have h : C = LinearMap.toMatrix b.basis b.basis f := by
    rw [LinearMap.toMatrix_eq_basisToMatrix]
    exact (Expresses.basis_iff ..).mp (by rw [b.coe_basis]; exact a)
  rw [h,LinearMap.charpoly_toMatrix]
  exact pure

theorem pure_from_reduction [Module.Finite ℚ_[p] W]
    {K : Type} [Field K] {J : Coh.{1} K ℚ_[p]} {l r : ℕ} [Fact l.Prime]
    (h : J.PureFrob l) {Y : SchFT K} (hy : SP Y)
    (hr : 0 < r) {F : Y ⟶ Y} (hf : IsFrob l r F)
    (e : W ≃ₗ[ℚ_[p]] J.g Y i) (a : ∀ v, e (f v) = J.pull F i (e v)) :
    PurePoly (l^r) i f.charpoly := by
  have := h.finite hy i
  have E : e.conj f = J.pull F i := by
    ext w
    obtain ⟨v,rfl⟩ := e.surjective w
    simp [a]
  rw [← LinearEquiv.charpoly_conj e f,E]
  exact h.pure hy hr hf i

def PureAction (q : ℕ) (i : ℤ) (f : Module.End ℚ_[p] W) : Prop :=
  ∀ [Module.Finite ℚ_[p] W], PurePoly q i f.charpoly

end Transfer

variable {H : Hall} {s : H.Mark} {X : SchFT H.A}
    {b : Marking H n (single X) i} {R : ArithmeticSystem p H n}
    {A : SFT (H.port (H.loc s)).idx.sp}

lemma pure_matrix_via [BettiMarkingLaws] (l : (single X).Leg (H.port (H.loc s)))
    (hr : b.DefinesArithmeticTransport R) (a : H.Route (H.loc s) (H.loc s))
    {W : Type 1} [AddCommGroup W] [Module ℚ_[p] W]
    (e : l.cell.ET p i ≃ₗ[ℚ_[p]] W) (f : Module.End ℚ_[p] W)
    (comm : ∀ x, e ((hr.ready.transportTower p i l l a).rat x) = f (e x))
    (pure : PureAction q i f) : PurePoly q i (R.tr s s a).val.charpoly :=
  from_action (basis_ordinary l b e) (action_ordinary l hr a e f comm) pure

def GoodTower {T : Deep.ATower.{1} p} {W : Type 1} [AddCommGroup W] [Module ℚ_[p] W]
    (t : T.Hom T) (f : Module.End ℚ_[p] W) : Prop :=
  ∃ e : T.Rat ≃ₗ[ℚ_[p]] W, ∀ x, e (t.rat x) = f (e x)

lemma good_cart {S : Scheme.{0}} {x : S.GeomPt} {X : SFT S} {A : SFT x.idx.sp}
    (a : SFT.Cart x.hom A X) (g : EtEmbedding x x)
    (h : IteratedPeriods.Etale.LisseCohomology (single X)) :
    GoodTower (h.transportTower p i (leg a) (leg a) g.path) (action a g p i) :=
  ⟨toOrd a p i,single_act a g h⟩

lemma pure_matrix_tower [BettiMarkingLaws] (l : (single X).Leg (H.port (H.loc s)))
    (hr : b.DefinesArithmeticTransport R) (a : H.Route (H.loc s) (H.loc s))
    {W : Type 1} [AddCommGroup W] [Module ℚ_[p] W]
    {f : Module.End ℚ_[p] W}
    (comm : GoodTower (hr.ready.transportTower p i l l a) f)
    (pure : PureAction q i f) : PurePoly q i (R.tr s s a).val.charpoly := by
  obtain ⟨e,he⟩ := comm
  exact pure_matrix_via l hr a e f he pure

lemma pure_matrix [BettiMarkingLaws] (a : SFT.Cart (H.port (H.loc s)).hom A X)
    (hr : b.DefinesArithmeticTransport R)
    (g : EtEmbedding (H.port (H.loc s)) (H.port (H.loc s)))
    (pure : PureAction q i (action a g p i)) :
    PurePoly q i (R.tr s s g.path).val.charpoly :=
  pure_matrix_tower (leg a) hr g.path (good_cart a g hr.ready) pure

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.pure_matrix
#print axioms JSP1045.FrobWeight.pure_from_reduction
