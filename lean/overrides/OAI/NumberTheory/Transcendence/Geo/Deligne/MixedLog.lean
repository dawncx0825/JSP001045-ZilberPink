/-
SPDX-License-Identifier: Apache-2.0
Adapted for JSP1045 from OpenAI/math (OpenAI and contributors).
Source: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Deligne/MixedLog.lean

This local replacement retains the public declarations. In the last proof
we transport Outcome through objectwise heterogeneous equalities. The
intermediate expressions prevent expensive reductions of the derived
section functors in a single kernel conversion.
-/
module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.LogPurity
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLeray
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Weight
public import OAI.NumberTheory.Transcendence.Geo.Log.Constants
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-!
# Mixed Hodge theory from logarithmic purity

Set up the comparison to smooth forms for the whole diagram
of good pairs. For any integrator we obtain strictness for F and
weights and a criterion for opposition via the unfiltered comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.Geo.MixedLog

open Analytic Deligne DiffSpace SnPair

attribute [local implicit_reducible] openF barF

variable {K : Type} [Field K] (s : K →+* ℂ)

abbrev T := (anSites s).pre (barF _)
abbrev S := (anSites s).pre (openF _)
abbrev B : Coeffs (S s) := (S s).constants ℂ
abbrev j : (S s).Map (T s) := (anSites s).preMap (snOpen _)

@[implicit_reducible] def L : Coeffs (T s) :=
  deRham.coeffs (logHolSpaces s)

def w : (L s).WFil := weightCoeffs _

open AlgebraicGeometry
abbrev onOpen := openF _ ⋙ SFT.anPlotFunctor (Sp.pt s)

@[implicit_reducible] def H : Coeffs (S s) :=
  deRham.coeffs (SnPair.openF _ ⋙ holSpaces s)

@[implicit_reducible] def R : Coeffs (S s) :=
  (PlotCat.smoothCoeffs .hol).pre (onOpen s)

def log : (L s).Arrow (H s) :=
  deRham.nat (spacesOpenHol s)

def u : (H s).Hom (R s) :=
  PlotCat.holToSmooth.cxHom.pre (onOpen s)

def a : (L s).Arrow (R s) :=
  (u s).arrow.comp (log s)

def co : (B s).Hom (H s) :=
  PlotCat.holConst.single.pre (onOpen s)

def b : (B s).Hom (R s) :=
  (PlotCat.smoothConst _).single.pre (onOpen s)

def σ : (R s).Hom (R s) :=
  (PlotCat.smoothBar _).cxHom.pre (onOpen s)

def c : (B s).Hom (B s) :=
  Coeffs.Hom.const _ (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)

lemma log_base : (log s).base = j s := rfl

lemma a_base : (a s).base = j s :=
  (Sites.Map.comp_id (log s).base).trans (log_base s)

lemma invol : (σ s).comp (σ s) = Coeffs.Hom.id _ :=
  congrArg (fun t => (CDGACoeffs.Map.cxHom t).pre (onOpen s)) (PlotCat.smoothBar_twice _)

lemma comm : (σ s).comp (b s) = (b s).comp (c s) := by
  apply Coeffs.Hom.arrow_injective
  rw [Coeffs.Hom.comp_arrow,Coeffs.Hom.comp_arrow]
  exact congrArg (fun t => Coeffs.Arrow.pre t (onOpen s)) (PlotCat.smoothBar_const _).single

lemma u_co : (u s).comp (co s) = b s := by
  have e : PlotCat.holToSmooth.cxHom.comp PlotCat.holConst.single =
      (PlotCat.smoothConst _).single := by
    apply Coeffs.Hom.arrow_injective
    rw [Coeffs.Hom.comp_arrow]
    refine PlotCat.holToSmooth_const.single.trans ?_
    change Coeffs.Arrow.comp _ (Coeffs.Arrow.const (Sites.Map.id _)
      (Cx.single.map 0 (AddMonoidHom.id ℂ))) = _
    rw [Cx.single.map_id, Coeffs.Arrow.const_id, Coeffs.Arrow.comp_id]
  exact congrArg (fun t => Coeffs.Hom.pre t (onOpen s)) e

attribute [local irreducible]
  CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg Geom.pushCx

lemma u_qiso : (u s).rg.Qiso :=
  fun Y => (Form.shOfHol_qiso (Y.unop.U.pt (Sp.pt s))).rg

lemma pure [LogPurity] : Coeffs.Log.PureOpen (w s) (j s) (a s) (σ s) (b s) (c s) where
  nonneg Y := Form.sh_isGE (Y.U.pt (Sp.pt s))
  nonnegB _ _ := Cx.single.isGE
  invol := invol s
  base := a_base s
  comm := comm s
  qiso Y := Form.shConst_qiso (Y.U.pt (Sp.pt s))
  opposed Y := LogPurity.opposed Y (Sp.pt s)

/-- Package the consequences. -/
structure Outcome {J : Type*} [Category* J] (I : Integrator J)
    {L H B : J ⥤ Cx} {F : ℤ → J ⥤ Cx}
    (log : Cx.NatX L H) (inc : ∀ p, Cx.NatX (F p) L)
    (co : Cx.NatX B H) (c : Cx.NatX B B) (t : FilTest B) : Prop where
  inj_F (p n) : Injective (I.hmap (inc p) n)
  inj_W (w n) : Injective (I.hmap (t.inc w) n)
  identify {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℤ}
    (e : V ≃+ I.H n B) (κ : V → V)
    {W P Q : ℤ → Submodule ℂ V}
    (hw : ∀ w x, x ∈ W w ↔ ∃ y, I.hmap (t.inc w) n y = I.hmap t.via n (e x))
    (hp : ∀ p x z, I.hmap log n z = I.hmap co n (e x) →
      (x ∈ P p ↔ ∃ y, I.hmap (inc p) n y = z))
    (hk : ∀ x, I.hmap c n (e x) = e (κ x))
    (hq : ∀ p x, x ∈ Q p ↔ κ x ∈ P p) :
    Groups.IsOpposed W P Q


variable [LogPurity] (I : Integrator (SNC K)ᵒᵖ)

section

attribute [local irreducible] L H R log u b co σ c

private theorem raw :
    Outcome I (log s).rg (fun p => ((L s).cut p).ι.rg)
      (co s).rg (c s).rg ((j s).weightTest (B s)) where
  inj_F := (pure s).injective_cut I
  inj_W := (pure s).injective_weight I
  identify {_} _ _ {n} e κ {_ _ _} hw hp hk hq := by
    refine (pure s).identify I e κ hw ?_ hk hq
    intro p x z g
    refine hp p x z ?_
    have hi : Injective (I.hmap (u s).rg n) := (I.qiso (u_qiso s) n).1
    rw [a, Coeffs.Arrow.rg_comp, Coeffs.Hom.rg_arrow, ← u_co,
      Coeffs.Hom.rg_comp, I.hmap_comp, I.hmap_comp] at g
    exact hi g

end

def conjugate : Cx.NatX ((anSites s).constants ℂ).Rsections
    ((anSites s).constants ℂ).Rsections :=
  (Coeffs.Hom.const (anSites s) (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)).rg


-- Each step below compares two presentations of the same map of complexes.
-- Keeping its source and target implicit avoids a simultaneous conversion
-- of the whole pair of diagrams.
omit [LogPurity] in
private theorem via_middle {α β γ : Type} {a : α} (b : β) {c : γ}
    (h : HEq a b) (g : HEq b c) : HEq a c := h.trans g

section
variable {J : Type*} [Category* J]
    (S : DiffSpace.SheafTheory) {X Y : J ⥤ DiffSpace}
    (η : X ⟶ Y) (i : Jᵒᵖ)
omit [LogPurity] in
private theorem log_app_heq : (S.hyper.nat η).app i ≍ (S.nat η).rg.app i := by
  refine via_middle (S.hyper.map (η.app i.unop)) HEq.rfl ?_
  refine via_middle ((S.data.map (η.app i.unop)).rg) HEq.rfl ?_
  refine via_middle (((S.nat η).app i.unop).rg) HEq.rfl ?_
  exact HEq.rfl
omit [LogPurity] in
private theorem inc_app_heq (p) : ((S.cut p).ι.hyper.eval Y).app i ≍ (((S.coeffs Y).cut p).ι.rg).app i := by
  refine via_middle ((S.cut p).ι.hyper.app (Y.obj i.unop)) HEq.rfl ?_
  refine via_middle (((S.cut p).ι.hom.app (Y.obj i.unop)).rg) HEq.rfl ?_
  refine via_middle ((((S.coeffs Y).cut p).ι.app i.unop).rg) HEq.rfl ?_
  exact HEq.rfl
omit [LogPurity] in
private theorem cut_eval_eq (p) : (S.cut p).sh.hyper.eval Y = ((S.coeffs Y).cut p).cx.Rsections :=
  Eq.trans ((S.cut p).sh.hyper_eval Y) rfl
end

omit [LogPurity] in
private theorem co_app_heq (i) : ((co s).rg).app i ≍ (restrictMap (toHol s)).app i := by
  refine via_middle (((co s).app i.unop).rg) HEq.rfl ?_
  refine via_middle ((PlotCat.holConst.single.app ((onOpen s).obj i.unop)).rg) HEq.rfl ?_
  refine via_middle ((PlotCat.holScalars.app ((onOpen s).obj i.unop)).augment) HEq.rfl ?_
  refine via_middle (PlotCat.holAugment.app (Opposite.op ((onOpen s).obj i.unop))) HEq.rfl ?_
  exact HEq.rfl

omit [LogPurity] in
private theorem transfer {J : Type*} [Category* J] (I : Integrator J)
    {L L' H H' B : J ⥤ Cx} {F F' : ℤ → J ⥤ Cx}
    {g : Cx.NatX L H} {g' : Cx.NatX L' H'} {i : ∀ p, Cx.NatX (F p) L}
    {i' : ∀ p, Cx.NatX (F' p) L'}
    {u : Cx.NatX B H} {u' : Cx.NatX B H'} {d : Cx.NatX B B} {t : FilTest B}
    (h : Outcome I g i u d t)
    (hL : L = L') (hH : H = H') (hF : ∀ p, F p = F' p)
    (hg : ∀ j, g.app j ≍ g'.app j)
    (hi : ∀ p j, (i p).app j ≍ (i' p).app j)
    (hu : ∀ j, u.app j ≍ u'.app j) : Outcome I g' i' u' d t := by
  subst L' H'
  have hF' := funext hF
  subst F'
  rw [← show g = g' from Cx.NatX.ext fun j => eq_of_heq (hg j),
      ← show i = i' from funext fun p => Cx.NatX.ext fun j => eq_of_heq (hi p j),
      ← show u = u' from Cx.NatX.ext fun j => eq_of_heq (hu j)]
  exact h

omit [LogPurity] in
private lemma c_rg : (c s).rg = restrictMap (conjugate s) := rfl

omit [LogPurity] in
private lemma weight_test :
    (j s).weightTest (B s) = snTest ((anSites s).constants ℂ) := rfl

set_option maxHeartbeats 850000 in
theorem outcome :
    Outcome I (LogHolOpen s) (LogHolinc s)
      (restrictMap (toHol s)) (restrictMap (conjugate s)) (snTest ((anSites s).constants ℂ)) := by
  rw [← c_rg, ← weight_test]
  refine transfer I (raw s I) (deRham.hyper_eval (logHolSpaces s)).symm
    ((deRham.hyper_eval (SnPair.openF _ ⋙ holSpaces s)).symm.trans
      (deRham.hyper.eval_reindex _ _)) ?_ ?_ ?_ (co_app_heq s)
  · exact fun p => (cut_eval_eq deRham (Y := logHolSpaces s) p).symm
  · exact fun i => (log_app_heq deRham (spacesOpenHol s) i).symm
  · exact fun p i => (inc_app_heq deRham (Y := logHolSpaces s) i p).symm

end OAI.NumberTheory.Transcendence.Geo.MixedLog
