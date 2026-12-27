import JSP1045.PinkPureProper
import JSP1045.PinkPureCharts

/-! A finite product of proper projective systems on prime quotients. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod AG
open OAI.NumberTheory.Transcendence Analytic Set
open _root_.AlgebraicGeometry

def PrimeSupply : Prop :=
  ∀ (n : PointedDomain) (_ : n.Prime) (s : n.PureDomainData) (L : FlagLine s.directStage)
    (_ : Peak L) (K : n.Level), n.IntegralNeat K →
    ∃ (K' : n.Level) (d : ℕ) (F : FormSystem (FlagLinePower.high L d) (n.deck K')),
      K'.val ≤ K.val ∧ ProperSystem F

structure PureModel (m : PointedDomain) where
  K : m.Level
  I : Type
  [fi : Fintype I]
  r : I → PrimeForms m
  h : ∀ i, (r i).AtLevel K
  n : I → ℕ
  F : ∀ i, FormSystem ((r i).lamp (n i)) (r i).group
  proper : ∀ i, ProperSystem (F i)
  imm : ∀ x, HolImmersionAt (fun y i => (proper i).eval ((r i).atPt y)) x
  compact : ∀ C : Set (∀ i, ↥(F i).good), IsCompact C → ∃ L : Set m.dom, IsCompact L ∧
    ∀ x, (fun i => (proper i).eval ((r i).atPt x)) ∈ C → ∃ g ∈ m.Gamma K, m.act g x ∈ L

attribute [instance] PureModel.fi

namespace PureModel
variable {m : PointedDomain} (P : PureModel m)

abbrev Y := ∀ i, ↥(P.F i).good
abbrev eval (x : m.dom) : P.Y := fun i => (P.proper i).eval ((P.r i).atPt x)

theorem invariant (g) (hg : g ∈ m.Gamma P.K) (x : m.dom) :
    P.eval (m.act g x) = P.eval x := by
  funext i
  apply Subtype.ext
  change (P.F i).map ((P.r i).a.f.onDom _) = (P.F i).map ((P.r i).a.f.onDom _)
  rw [(P.r i).a.f.act (m.Gamma_moves P.K hg)]
  exact (P.F i).invariant (g := ⟨_,(P.r i).a.f.moves (m.Gamma_moves P.K hg)⟩)
    (P.h i g hg) _

def branch : Branch m := by
  letI : CategoryTheory.MorphismProperty.IsStableUnderComposition (C := Scheme.{0}) @IsQuasiProjective :=
    ⟨fun f g hf hg => IsQuasiProjective.comp f g⟩
  exact { level := P.K
          Y := P.Y
          smooth := smooth_pi fun i => (P.F i).good_open.openImm_val.smooth inferInstance
          qp := prop_pi @IsQuasiProjective fun i => imm_val.quasiProjective inferInstance
          f := P.eval
          imm := P.imm
          inv := P.invariant
          compact := P.compact }

end PureModel
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.PureModel.branch
