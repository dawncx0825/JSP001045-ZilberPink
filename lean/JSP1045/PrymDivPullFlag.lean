import JSP1045.PrymDivFlagBase
import JSP1045.PrymDivFlagAt
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 60000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems Geo
open OAI.AlgebraicGeometry.ZilberPink Coefficients

attribute [local irreducible] CxSh.god CxSh.sectionCx Cx.H Cx.Hom.H
  CxSh.Arrow.onSection CxSh.Arrow.rg CxSh.intoRsections
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  Cell.periodN Cell.F Cell.coh Cell.cohSingleIso
variable {J : Hall} {k : ℕ}
    {Y : SchFT J.A} {l : Y ⟶ Y} {V : Coeff J (Fin k)}
    {A : Type} [CommRing A] {σ : J.A →+* A} {W : SchFT A}
    (b : Cart (Sp.map σ) W Y) {N : AntiMarking Y l V.toArithmeticSystem}




def holStep {K : Type} [Field K] (Z : Cell (SchFT K)) (z : Z.HD 1) : Prop :=
  z ∈ Z.FD 1 1

abbrev pulledClass {K : Type} [Field K] (r : A →+* K)
    (X : Cell (SchFT A)) (Z : Cell (SchFT K)) (f : Cell.Along Z X (Sp.map r)) (z : X.HN 1) :
    Z.HD 1 := Z.fromN 1 (f.pullN 1 z)

private theorem transfer_step [Geo.Comparison] {K : Type} [Field K]
    (t : A →+* ℂ) (X : Cell (SchFT A)) (δ : X ⟶ X) (z : X.HN 1)
    (r : A →+* K) (s : K →+* ℂ) (h : s.comp r = t)
    (Z : Cell (SchFT K)) (a : Cell.Along Z X (Sp.map r)) (d : Z ⟶ Z)
    (comm : a.Comm a d δ) (hz : holStep Z (pulledClass r X Z a z)) :
    liftedFlag t X (splitValue t X δ z) r s h Z a :=
  liftedFlag.of_anti t X δ z r s h Z a d comm (period_mem_F Z s 1 hz)
#print axioms transfer_step

private theorem via_cell [Extraction] [Geo.Comparison] [IsProjective W.π]
    {K : Type} [Field K] {z : (single W).HN 1} (hz : FromGlobal z)
    (t : A →+* ℂ) (δ : W ⟶ W)
    (r : A →+* K) (s : K →+* ℂ) (h : s.comp r = t)
    (Z : SchFT K) (a : Cart (Sp.map r) Z W)
    (d : Z ⟶ Z) (hd : a.Comm a d δ) :
    holStep (single Z) (pulledClass r (@Cell.single (SFT (Sp A)) _ W)
      (@Cell.single (SFT (Sp K)) _ Z) (Cell.Along.singleCart a) z) →
      liftedFlag t (single W) (splitValue t (single W) (singleMap δ) z)
        r s h (single Z) (Cell.Along.singleCart a) :=
  transfer_step t (@Cell.single (SFT (Sp A)) _ W) (singleMap δ) z r s h (@Cell.single (SFT (Sp K)) _ Z)
    (Cell.Along.singleCart a) (singleMap d) (Cell.Along.comm_singleCart hd)
#print axioms via_cell

open JSP1045.PanelGrowth Opposite LogSch LogFam Cx
private theorem from_forms [Extraction] {K : Type} [Field K] (s : K →+* ℂ)
    {Z : SchFT K} [IsProjective Z.π] {v : Z.AlgForms.E 1} (hv : Z.AlgForms.Cycle v) :
    holStep (single Z) (Z.formsD 1 (Z.AlgForms.cl v)) :=
  (SFT.extendsLog_of_projective s Z v).mem_FD hv
#print axioms from_forms

private theorem bridge
    {K : Type} [Field K] (z : (single W).HN 1)
    (r : A →+* K) {Z : SchFT K}
    (a : SFT.Cart (Sp.map r) Z W) :
    pulledClass r (@Cell.single (SFT (Sp A)) _ W)
      (@Cell.single (SFT (Sp K)) _ Z) (Cell.Along.singleCart a) z =
      (single Z).fromN 1 ((Cell.Along.singleCart a).pullN 1 z) := rfl
#print axioms bridge

private theorem globalRaw [Extraction] [IsProjective W.π]
    {K : Type} [Field K] {z : (single W).HN 1} (hz : FromGlobal z)
    (r : A →+* K) (s : K →+* ℂ) {Z : SchFT K}
    (a : SFT.Cart (Sp.map r) Z W) :
    holStep (single Z) ((single Z).fromN 1 ((Cell.Along.singleCart a).pullN 1 z)) := by
  obtain ⟨q,hq,rfl⟩ := hz
  have : IsProjective Z.π := MorphismProperty.of_isPullback (P := @IsProjective) a.pb
    (inferInstanceAs (IsProjective W.π))
  rw [single_specialize a hq]
  exact from_forms s (Z := Z) (hq.map (Cell.Along.pullObj (NΓbase r) a.hom a.over))
#print axioms globalRaw

private theorem globalStep [Extraction] [IsProjective W.π]
    {K : Type} [Field K] {z : (single W).HN 1} (hz : FromGlobal z)
    (r : A →+* K) (s : K →+* ℂ) {Z : SchFT K}
    (a : SFT.Cart (Sp.map r) Z W) :
    holStep (single Z) (pulledClass r (@Cell.single (SFT (Sp A)) _ W)
      (@Cell.single (SFT (Sp K)) _ Z) (Cell.Along.singleCart a) z) := by
  rw [bridge z r a]
  exact globalRaw hz r s a
#print axioms globalStep

theorem pull_flag [Extraction] [Geo.Comparison] [IsProjective W.π]
    {K : Type} [Field K] {z : (single W).HN 1} (hz : FromGlobal z)
    (t : A →+* ℂ) (δ : W ⟶ W)
    (r : A →+* K) (s : K →+* ℂ) (h : s.comp r = t)
    (Z : SchFT K) (a : Cart (Sp.map r) Z W)
    (d : Z ⟶ Z) (hd : a.Comm a d δ) :
    liftedFlag t (single W) (splitValue t (single W) (singleMap δ) z)
      r s h (single Z) (Cell.Along.singleCart a) :=
  via_cell hz t δ r s h Z a d hd (globalStep hz r s a)
end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.pull_flag
