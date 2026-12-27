import JSP1045.MarkFrobAction
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing

/-! At a generic complex point the H⁰ transport of a finite étale
family has finite image. We need no splitting cover: the underlying
function on geometric points determines all its torsion pullbacks. -/
noncomputable section
set_option maxHeartbeats 45000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Matrix Module Set Filter Function Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  IteratedPeriods IteratedPeriods.Etale Deep FrobWeight

private lemma pull_eq {S : Scheme.{0}} {f g : S ⟶ S} (h : ∀ x, f x = g x) :
    Et.pullQ 2 0 f = Et.pullQ 2 0 g := by
  suffices e : Et.pullTower 2 0 f = Et.pullTower 2 0 g from congrArg ATower.Hom.rat e
  refine ATower.Hom.ext fun j x => ?_
  obtain ⟨a,rfl⟩ := (Et.lcEquiv _ _).surjective x
  change Et.pullH _ f 0 (Et.lcEquiv S (ZMod (2 ^ j)) a) = Et.pullH _ g 0 _
  rw [Et.pullH_apply,Et.pullH_apply,
    Et.pull_lcEquiv,Et.pull_lcEquiv]
  exact congrArg (Et.lcEquiv _ _) (LocallyConstant.ext fun y => congrArg a (h y))

private lemma same_tower {S : Scheme.{0}} {x : S.GeomPt} {X : SFT S} {A : SFT x.idx.sp}
    (a : SFT.Cart x.hom A X) (g h : EtEmbedding x x)
    (k : LisseCohomology (single X))
    (c : ∀ t : A.X, (a.act (Sp.map g.hom) g.comm).hom t = (a.act (Sp.map h.hom) h.comm).hom t) :
    (k.transportTower 2 0 (leg a) (leg a) g.path).rat =
      (k.transportTower 2 0 (leg a) (leg a) h.path).rat := by
  apply LinearMap.ext
  intro z
  apply (toOrd a 2 0).injective
  rw [single_act a g k,single_act a h k]
  exact DFunLike.congr_fun (pull_eq c) _

variable {H : Hall} {s : H.Mark} {n : Type} [Fintype n] [DecidableEq n]
    {D : SchFT H.A} {m : Marking H n (single D) 0} {Y : ArithmeticSystem 2 H n}

lemma zeroth_same_action [BettiMarkingLaws] (e : m.DefinesArithmeticTransport Y)
    {A : SFT (H.port (H.loc s)).idx.sp} (a : SFT.Cart (H.port (H.loc s)).hom A D)
    (g h : EtEmbedding (H.port (H.loc s)) (H.port (H.loc s)))
    (c : ∀ t : A.X, (a.act (Sp.map g.hom) g.comm).hom t = (a.act (Sp.map h.hom) h.comm).hom t) :
    Y.tr s s g.path = Y.tr s s h.path := by
  let l := leg a
  have b : (e.ready.transportTower 2 0 l l g.path).rat =
      (e.ready.transportTower 2 0 l l h.path).rat := same_tower a g h e.ready c
  obtain ⟨v,hv,_⟩ := BettiMarkingLaws.basis 2 m s l
  have eq (r : H.Route (H.loc s) (H.loc s)) :
      Expresses (Y.tr s s r).val ((e.ready.transportTower 2 0 l l r).rat ∘ m.et 2 s l)
        (m.et 2 s l) := ⟨e.tr s s r l l⟩
  have er := eq g.path
  rw [b] at er
  exact Units.ext (er.unique (eq h.path) (hv ▸ v.linearIndependent))

end JSP1045.Prym
#print axioms JSP1045.Prym.zeroth_same_action
