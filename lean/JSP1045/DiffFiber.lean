/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Katz/Fiber.lean
Changes for JSP1045. Restrict to analytic period derivatives on the
smooth interior. Separate the local calculus from absolute comparisons,
arithmetic realizations and logarithmic compactification.
-/
module
public import OAI.NumberTheory.Transcendence.Geo.Katz.Disk
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Katz

open Analytic LogFam Geo

namespace Fiber

variable {J : Type*} [Category* J]
  {K : Type} [CommRing K]
  (κ : K →+* ℂ) (Y : J ⥤ SchFT K)
  (W : Cell J) (i : ℤ)

abbrev alg := Y ⋙ ofSFT _

abbrev an := Y ⋙ SFT.anFunctor (Sp.pt κ)

abbrev fc := (fiber κ Y).absDiff.cdga

abbrev c : (fc κ Y).ConstMap ℂ := (fiber κ Y).abs_over.constMap

abbrev ac := constMap (alg Y) (LogSch.spScalars K)

def arrow : (forms (alg Y)).Arrow (fc κ Y) := (cmp_allows κ Y).map.arrow

lemma scalar (j : J) (b : K) :
    ((cmp κ Y).toMap.app j).ring.sections
      (((alg Y).obj j).scalarSection (LogSch.spScalars K) b) =
      ((fiber κ Y).pl.obj j).A.holScalar (κ b) :=
  compareSpaces_scalar κ (Y.obj j) b

lemma maps : (ac Y).Maps (c κ Y) κ (arrow κ Y) :=
  (cmp_allows κ Y).maps _ _ _ (scalar κ Y)

def H : AddCommGrpCat := (fc κ Y).cx.hcell W i

instance : Module ℂ (H κ Y W i) :=
  letI := (c κ Y).scalar
  inferInstanceAs (Module ℂ ((fc κ Y).cx.hcell W i))

def compare : hcell (alg Y) W i →ₛₗ[κ] H κ Y W i :=
  letI := (c κ Y).scalar
  letI := (ac Y).scalar
  let φ : (forms (alg Y)).cx.hcell W i →ₛₗ[κ] H κ Y W i :=
    { (arrow κ Y).cx.hcell W i with map_smul' := (maps κ Y).semilinear.hcell_smul W i }
  φ.comp (hcoeff (alg Y) (LogSch.spScalars K) W i).toLinearMap

lemma compare_apply (u : hcell (alg Y) W i) :
    letI := (ac Y).scalar
    compare κ Y W i u =
      (arrow κ Y).cx.hcell W i (hcoeff (alg Y) (LogSch.spScalars K) W i u) := rfl

def betti : W.HSh (an κ Y) ℂ i →+ H κ Y W i :=
  (c κ Y).single.arrow.hcell W i

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

private theorem via {α β γ : Type} {a : α} (b : β) {c : γ}
    (h : HEq a b) (g : HEq b c) : HEq a c := h.trans g

private theorem calc_rg {I : Type*} [Category* I] (F : J ⥤ I)
    {A B : I ⥤ DiffSpace} (u : A ⟶ B) (j : Jᵒᵖ) :
    (DiffSpace.allows (Functor.whiskerLeft F u)).map.arrow.cx.rg.app j ≍
      ((DiffSpace.derived.nat u).whisker F.op).app j := by
  refine via (((DiffSpace.allows (Functor.whiskerLeft F u)).map.arrow.cx.app j.unop).rg) HEq.rfl ?_
  refine via ((DiffSpace.deRham.data.map (u.app (F.obj j.unop))).rg) HEq.rfl ?_
  refine via (DiffSpace.derived.map (u.app (F.obj j.unop))) HEq.rfl ?_
  refine via ((DiffSpace.derived.nat u).app (F.op.obj j)) HEq.rfl ?_
  exact HEq.rfl

private theorem image_DR_app (j : Jᵒᵖ) :
    (arrow κ Y).cx.rg.app j ≍ ((NtoHol κ).whisker Y.op).app j :=
  calc_rg Y (compareSpaces κ) j

private theorem image_B_app (j : Jᵒᵖ) :
    (c κ Y).single.rg.app j ≍ ((toHol κ).whisker Y.op).app j := by
  let x := (SFT.anPlotFunctor (Sp.pt κ)).obj (Y.obj j.unop)
  refine via (((c κ Y).single.app j.unop).rg) HEq.rfl ?_
  refine via ((PlotCat.holConst.single.app x).rg) HEq.rfl ?_
  refine via ((PlotCat.holScalars.app x).augment) HEq.rfl ?_
  refine via (PlotCat.holAugment.app (Opposite.op x)) HEq.rfl ?_
  exact HEq.rfl

private theorem identify {L H B L' H' B' : Jᵒᵖ ⥤ Cx}
    (f : Cx.NatX L H) (g : Cx.NatX B H)
    (f' : Cx.NatX L' H') (g' : Cx.NatX B' H')
    (l : L = L') (h : H = H') (b : B = B')
    (ef : ∀ j, f.app j ≍ f'.app j) (eg : ∀ j, g.app j ≍ g'.app j)
    (x : (W.coh L).H i) (z : (W.coh B).H i)
    (x' : (W.coh L').H i) (z' : (W.coh B').H i)
    (ex : x ≍ x') (ez : z ≍ z')
    (e : (W.cohNat f).H i x = (W.cohNat g).H i z) :
    (W.cohNat f').H i x' = (W.cohNat g').H i z' := by
  subst L' H' B'
  rw [← show f = f' from Cx.NatX.ext fun j => eq_of_heq (ef j),
      ← show g = g' from Cx.NatX.ext fun j => eq_of_heq (eg j),
      ← eq_of_heq ex, ← eq_of_heq ez]
  exact e

private theorem fiberalg :
    (forms (alg Y)).cx.Rsections = Y.op ⋙ N K :=
  ((coeffs (ofSFT (Sp K))).Rsections_pre Y).trans
    (congrArg (fun F => Y.op ⋙ F) (DR_eq (ofSFT (Sp K))).symm)

private theorem fiberhol :
    (fc κ Y).cx.Rsections = Y.op ⋙ Hol κ :=
  ((DiffSpace.deRham.coeffs (holSpaces κ)).Rsections_pre Y).trans
    (congrArg (fun F => Y.op ⋙ F) (DiffSpace.deRham.hyper_eval (holSpaces κ)).symm)

private theorem fiberbetti :
    ((topSites.pre (an κ Y)).constants ℂ).Rsections =
      Y.op ⋙ (SFT.anFunctor (Sp.pt κ)).op ⋙ Betti.sheafTheory ℂ :=
  ((topSites.pre (SFT.anFunctor (Sp.pt κ))).constants ℂ).Rsections_pre Y

private theorem transfer {S T : Sites J} {L : Coeffs S} {H B : Coeffs T}
    {L' H' B' : Jᵒᵖ ⥤ Cx}
    (f : L.Arrow H) (g : B.Hom H)
    (f' : Cx.NatX L' H') (g' : Cx.NatX B' H')
    (l : L.Rsections = L') (h : H.Rsections = H') (b : B.Rsections = B')
    (ef : ∀ j, f.rg.app j ≍ f'.app j) (eg : ∀ j, g.rg.app j ≍ g'.app j)
    (x : L.hcell W i) (z : B.hcell W i)
    (x' : (W.coh L').H i) (z' : (W.coh B').H i)
    (ex : x ≍ x') (ez : z ≍ z')
    (e : f.hcell W i x = g.arrow.hcell W i z) :
    (W.cohNat f').H i x' = (W.cohNat g').H i z' :=
  identify W i f.rg g.rg f' g' l h b ef eg x z x' z' ex ez
    (e.trans (DFunLike.congr_fun (Coeffs.Hom.hcell_arrow g W i) z))

private lemma trans_raw (x : (forms (alg Y)).cx.hcell W i)
    (z : ((topSites.pre (an κ Y)).constants ℂ).hcell W i)
    (x' : (W.coh (Y.op ⋙ N K)).H i)
    (z' : (W.coh (Y.op ⋙ (SFT.anFunctor (Sp.pt κ)).op ⋙ Betti.sheafTheory ℂ)).H i)
    (e : x ≍ x') (d : z ≍ z')
    (h : (arrow κ Y).cx.hcell W i x = (c κ Y).single.arrow.hcell W i z) :
    (W.cohNat ((NtoHol κ).whisker Y.op)).H i x' =
      (W.cohNat ((toHol κ).whisker Y.op)).H i z' :=
  transfer W i (arrow κ Y).cx (c κ Y).single
    ((NtoHol κ).whisker Y.op) ((toHol κ).whisker Y.op)
    (fiberalg Y) (fiberhol κ Y) (fiberbetti κ Y) (image_DR_app κ Y) (image_B_app κ Y)
    x z x' z' e d h

private theorem algX {S : LogSch} {R : Type} [CommRing R] (F : J ⥤ LogFam S)
    (α : R →+* S.X.𝒪.Sections) (x : hcell F W i) :
    letI := (constMap F α).scalar
    (hcoeff F α W i x) ≍ x := HEq.rfl

private theorem geomX (x : hcell (alg Y) W i) :
    letI := (ac Y).scalar
    (hcoeff (alg Y) (LogSch.spScalars K) W i x) ≍ (show (W.coh (Y.op ⋙ N K)).H i from x) :=
  algX W i _ _ _

private theorem geomZ (z : W.HSh (an κ Y) ℂ i) :
    (show ((topSites.pre (an κ Y)).constants ℂ).hcell W i from z) ≍
    (show (W.coh (Y.op ⋙ (SFT.anFunctor (Sp.pt κ)).op ⋙ Betti.sheafTheory ℂ)).H i from z) :=
  HEq.rfl

private theorem geomH (x : hcell (alg Y) W i) (z : W.HSh (an κ Y) ℂ i)
    (h : compare κ Y W i x = betti κ Y W i z) :
    letI := (ac Y).scalar
    (arrow κ Y).cx.hcell W i (hcoeff (alg Y) (LogSch.spScalars K) W i x) =
      (c κ Y).single.arrow.hcell W i z :=
  (compare_apply κ Y W i x).symm.trans h

private lemma bridge (x : hcell (alg Y) W i) (z : W.HSh (an κ Y) ℂ i)
    (h : compare κ Y W i x = betti κ Y W i z) :
    (W.cohNat ((NtoHol κ).whisker Y.op)).H i x =
      (W.cohNat ((toHol κ).whisker Y.op)).H i z :=
  letI := (ac Y).scalar
  trans_raw κ Y W i (hcoeff (alg Y) (LogSch.spScalars K) W i x) z x z (geomX Y W i x) (geomZ κ Y W i z)
    (geomH κ Y W i x z h)

attribute [local irreducible] compare betti toHol

theorem period
    (x : (W.map Y).HN i) (y : (W.map Y).HB (Sp.pt κ) ℂ i)
    (z : W.HSh (an κ Y) ℂ i)
    (hz : Cell.Zig (W.mapS Y _ ℂ i y) z)
    (h : compare κ Y W i (W.mapN Y i x) = betti κ Y W i z) :
    (W.map Y).PeriodNRel κ i x y := by
  let e : ((W.map Y).HSh (SFT.anFunctor (Sp.pt κ)) ℂ i) ≃+ (W.HSh (an κ Y) ℂ i) :=
    ((topSites.pre _).constants ℂ).hpre Y W i
  obtain ⟨z, rfl⟩ := e.surjective z
  refine ⟨z, (Cell.zig_map_iff ..).mpr hz, ?_⟩
  refine (Cx.isoH (W.cohMapIso Y (Hol κ)) i).injective ?_
  exact (Cx.Hom.H_square (Cell.cohMapIso_nat Y _ (NtoHol κ)) i x).trans
    ((bridge κ Y W i (W.mapN Y i x) (e z) h).trans
      (Cx.Hom.H_square (Cell.cohMapIso_nat Y _ (toHol κ)) i z).symm)

end Fiber

open HolRing

lemma _root_.OAI.NumberTheory.Transcendence.Analytic.HolSheaf.sections_ext
    {X : Type} [TopologicalSpace X] [Plots X] {s t : (HolSheaf X).Sections}
    (h : ∀ x : X, value (s x ()) = value (t x ())) : s = t := by
  ext x
  exact (HolSheaf.regAt_values (s.isGlobal.regAt x)).2.symm.trans
    ((congrArg (holGerm x) (funext h)).trans (HolSheaf.regAt_values (t.isGlobal.regAt x)).2)


end OAI.NumberTheory.Transcendence.Katz
