import OAI.NumberTheory.Transcendence.IteratedPeriods.Kummer.Global.MarkedPairs
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality

/-! Degree zero on a finite list of rational sections. Every Galois
loop fixes this part integrally, since it fixes the individual points. -/
noncomputable section
set_option maxHeartbeats 12000
namespace JSP1045.FrobWeight

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Module SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  IteratedPeriods IteratedPeriods.Kummer.Global Deep

variable {S T : Scheme.{0}} (I : Type) [Finite I]

private lemma map_marks (u : S ⟶ T) (i : I) :
    (markIn S i).hom ≫ (markCart u I).hom = u ≫ (markIn T i).hom :=
  (markIn_comm u i).eq

private lemma marks_comp (f : S ⟶ S) (u : S ⟶ T) (e : f ≫ u = u) :
    (markCart f I).hom ≫ (markCart u I).hom = (markCart u I).hom := by
  apply (cancel_epi (markIso S I).hom).mp
  apply Sigma.hom_ext
  intro i
  rw [markIso_in_assoc,markIso_in_assoc,← Category.assoc,map_marks,Category.assoc,
    map_marks,← Category.assoc,e]

private lemma marks_point {K : Type} [Field K] (f : Sp K ⟶ Sp K)
    (x : (markObj (Sp K) I).X) : (markCart f I).hom x = x := by
  obtain ⟨i,y,rfl⟩ := mark_cases _ x
  change ((markIn (Sp K) i).hom ≫ (markCart f I).hom) y = _
  rw [map_marks,Scheme.Hom.comp_apply,Subsingleton.elim (f y) y]

private lemma marks_pull {K : Type} [Field K] (f : Sp K ⟶ Sp K)
    (R : Type) [Ring R] (z : Et.cohom R (markObj (Sp K) I).X 0) :
    Et.pullH R (markCart f I).hom 0 z = z := by
  obtain ⟨x,rfl⟩ := (Et.lcEquiv _ _).surjective z
  rw [Et.pullH_apply,Et.pull_lcEquiv]
  apply congrArg (Et.lcEquiv _ _)
  exact LocallyConstant.ext fun y => congrArg x (marks_point I f y)

private lemma marks_tower {K : Type} [Field K] (f : Sp K ⟶ Sp K)
    (p : ℕ) [Fact p.Prime] :
    (Along.singleCart (markCart f I)).pullEtTower p 0 = ATower.Hom.id _ := by
  refine ATower.Hom.ext fun a z => ?_
  apply (singleEX (SFT.forget (Sp K)) (ZMod (p^a)) 0 (markObj (Sp K) I)).injective
  exact (Along.singleEX_pullHet _ _ _ (markCart f I).over z).trans (marks_pull I f _ _)

private def marks_leg (x : S.GeomPt) : (single (markObj S I)).Leg x :=
  ⟨_,Along.singleCart (markCart x.hom I),Along.isCart_singleCart _⟩

private lemma marks_transport {x : S.GeomPt} (a : EtEmbedding x x)
    (h : IteratedPeriods.Etale.LisseCohomology (single (markObj S I)))
    (p : ℕ) [Fact p.Prime] :
    h.transportTower p 0 (marks_leg I x) (marks_leg I x) a.path = ATower.Hom.id _ := by
  rw [h.transportTower_embedding p 0 _ _ a (Along.singleCart (markCart (Sp.map a.hom) I)) ?_]
  · exact marks_tower I _ _
  · unfold marks_leg
    ext i j
    simp only [Along.singleCart,comp_f]
    simp
    exact (ZArrow.of_comp_of _ _).trans (congrArg FreeAbelianGroup.of (marks_comp I _ _ a.comm))

private lemma tr_of_identity [BettiMarkingLaws] {H : Hall}
    {n : Type} [Fintype n] [DecidableEq n]
    {X : Cell (SchFT H.A)} {i : ℤ} {m : Marking H n X i}
    {p : ℕ} [Fact p.Prime] {R : ArithmeticSystem p H n}
    (hr : m.DefinesArithmeticTransport R) (s : H.Mark)
    (l : X.Leg (H.port (H.loc s))) (a : H.Route (H.loc s) (H.loc s))
    (he : hr.ready.transportTower p i l l a = ATower.Hom.id _) :
    R.tr s s a = 1 := by
  obtain ⟨b,hb,_⟩ := BettiMarkingLaws.basis p m s l
  have eq : Expresses (R.tr s s a).val (m.et p s l) (m.et p s l) := by
    constructor
    intro j
    have k := hr.tr s s a l l j
    rw [he,ATower.Hom.id_rat] at k
    exact k
  exact Units.ext (eq.unique (Expresses.one _) (hb ▸ b.linearIndependent))

theorem marks_fixed [BettiMarkingLaws] {H : Hall}
    {n : Type} [Fintype n] [DecidableEq n]
    {m : Marking H n (single (markObj (Sp H.A) I)) 0}
    {p : ℕ} [Fact p.Prime] {R : ArithmeticSystem p H n}
    (hr : m.DefinesArithmeticTransport R) (s : H.Mark)
    (a : EtEmbedding (H.port (H.loc s)) (H.port (H.loc s))) :
    R.tr s s a.path = 1 :=
  tr_of_identity hr s (marks_leg I _) a.path (marks_transport I a hr.ready p)

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.marks_fixed
