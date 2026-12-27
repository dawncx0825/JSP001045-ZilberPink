/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/IteratedPeriods/GaussManin/Comparison.lean
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/IteratedPeriods/GaussManin/Coordinates.lean
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/IteratedPeriods/GaussManin/Horizontality.lean
Changes for JSP1045. Restrict to analytic period derivatives on the
smooth interior. Separate the local calculus from absolute comparisons,
arithmetic realizations and logarithmic compactification.
-/
module
public import JSP1045.DiffEtaleDiskTransport
public import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalTensorOperations
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import OAI.Analysis.Nash.GaloisOrbit
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.Hartogs
public import OAI.NumberTheory.Transcendence.Cell.RelativePeriods
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase
import OAI.Analysis.MultivariableLinearODE
import OAI.Analysis.ODE.Linear

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin

open Filter _root_.Topology
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.IteratedPeriods FieldDifferentials
open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber

variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] {t : ι → A}
  {n : Type} [DecidableEq n] [Fintype n]

section CoordinatePatch
variable {K : Type} [CommRing K] [Algebra K ℂ] [Algebra K A]

/-- Neighborhoods, pointwise topology. -/
def nearPt (x : A →ₐ[K] ℂ) : Filter (A →ₐ[K] ℂ) :=
  Filter.comap (fun q : A →ₐ[K] ℂ => (q : A → ℂ)) (𝓝 (x : A → ℂ))

variable (K) in
/-- Open coordinate patch. -/
structure CoordinatePatch (t : ι → A) where
  s : Set (ι → ℂ)
  isOpen : IsOpen s
  pt : (ι → ℂ) → A →ₐ[K] ℂ
  hol (r : A) : AnalyticOnNhd ℂ (fun z => pt z r) s
  coord {z} : z ∈ s → pt z ∘ t = z
  openImage {z} : z ∈ s → ∀ᶠ q : A →ₐ[K] ℂ in nearPt (pt z), q ∘ t ∈ s ∧ pt (q ∘ t) = q

abbrev CoordinatePatch.p (c : CoordinatePatch K t) (z : c.s) : A →ₐ[K] ℂ := c.pt z

def CoordinatePatch.probe (c : CoordinatePatch K t) : C(c.s, (Sp A).pt ℂ) :=
  ⟨fun z => Sp.pt (c.p z).toRingHom,
    Sp.continuous_pt fun r => (c.hol r).continuousOn.domRestrict⟩

end CoordinatePatch

variable {K : Type} [Field K] [Algebra K ℂ] [Algebra K A]

/-- Weak Betti stability hypothesis for Y (automatic for log pairs).
Over a contractible test, equality of two sections at a point propagates. -/
def Stable (Y : Cell (SchFT A)) (d : ℤ)
    {T : Type} [TopologicalSpace T] (p : C(T, (Sp A).pt ℂ)) : Prop :=
  ∀ {D : Type} [TopologicalSpace D] [ContractibleSpace D]
    (g : C(D, T)) (u v : D) (a b : Y.probeB (p.comp g) ℂ d),
    Y.evB ℂ d (p.comp g) u rfl a = Y.evB ℂ d (p.comp g) u rfl b →
    Y.evB ℂ d (p.comp g) v rfl a = Y.evB ℂ d (p.comp g) v rfl b

end OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin
end
noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin

open Filter _root_.Topology
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.IteratedPeriods FieldDifferentials
open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber

variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] {t : ι → A}

section Patches
variable {K : Type} [CommRing K] [Algebra K ℂ] [Algebra K A]

lemma tends (x : A →ₐ[K] ℂ) :
    Tendsto (fun q : A →ₐ[K] ℂ => (q : A → ℂ)) (nearPt x) (𝓝 (x : A → ℂ)) :=
  tendsto_comap

/-- Shrinking a patch. -/
@[expose] public def CoordinatePatch.shrink (c : CoordinatePatch K t) (s : Set (ι → ℂ))
    (op : IsOpen s) (sub : s ⊆ c.s) : CoordinatePatch K t where
  s := s
  isOpen := op
  pt := c.pt
  hol r := (c.hol r).mono sub
  coord hz := c.coord (sub hz)
  openImage {z} hz := by
    have h : Tendsto (fun q : A →ₐ[K] ℂ => q ∘ t) (nearPt (c.pt z)) (𝓝 (c.pt z ∘ t)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp (tends _) _
    rw [c.coord (sub hz)] at h
    filter_upwards [h.eventually (op.eventually_mem hz), c.openImage (sub hz)]
      with _ m e using ⟨m, e.2⟩

variable (A K) in
abbrev CoordinateFiber := (Sp.map (algebraMap K A)).An (Sp.pt (algebraMap K ℂ))

def fromFiber (x : CoordinateFiber A K) : A →ₐ[K] ℂ :=
  { x.val.toRingHom with
    commutes' := by
      have h := x.property
      rw [Sp.map_pt] at h
      have e := congrArg Scheme.pt.toRingHom h
      simp only [Sp.toRingHom_pt] at e
      exact DFunLike.congr_fun e }

def toFiber (x : A →ₐ[K] ℂ) : CoordinateFiber A K :=
  ⟨Sp.pt x.toRingHom, by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    exact congrArg _ (RingHom.ext x.commutes)⟩

lemma fromFiber_toFiber (x : A →ₐ[K] ℂ) : fromFiber (toFiber x) = x :=
  let h := DFunLike.congr_fun (Sp.toRingHom_pt x.toRingHom)
  AlgHom.ext h

lemma tendsto_toFiber (x : CoordinateFiber A K) :
    Tendsto toFiber (nearPt (fromFiber x)) (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  apply (Sp.isEmbedding_toRingHom A).tendsto_nhds_iff.mpr
  change Tendsto (fun q => (fromFiber (toFiber q) : A → ℂ)) _ _
  simp_rw [fromFiber_toFiber]
  exact tends _

open Analytic in
lemma patches (fp : (algebraMap K A).FinitePresentation)
    (h : (algebraMap K A).FormalChart t) (x : A →ₐ[K] ℂ) :
    ∃ (c : CoordinatePatch K t) (z : c.s), c.p z = x := by
  obtain ⟨c, hx, e⟩ := (Sp.chart_map fp h (toFiber x).val.support).exists_anChart (x := toFiber x)
    (fun j => Sp.raw (t j)) (fun _ => Sp.regAt_raw _ _)
  simp only [Sp.eval_raw] at e
  have coord (y : CoordinateFiber A K) : c y = fromFiber y ∘ t := congrFun e y
  refine ⟨⟨c.target, c.open_target, fromFiber ∘ c.symm,
    fun r z hz => ?_, fun hz => (coord _).symm.trans (c.right_inv hz),
    fun hz => ?_⟩, ⟨_, c.map_source hx⟩,
    (congrArg _ (c.left_inv hx)).trans (fromFiber_toFiber x)⟩
  · exact ((Sp.regAt_toRingHom_apply (k := .hol) _ r).comp
      (regAt_subtype_val.comp (c.regOn_symm hz))).analyticAt
  · filter_upwards [(tendsto_toFiber _).eventually (c.open_source.eventually_mem (c.map_target hz))]
      with q hq
    have eq : c (toFiber q) = q ∘ t := by rw [coord, fromFiber_toFiber]
    rw [← eq]
    exact ⟨c.map_source hq, (congrArg _ (c.left_inv hq)).trans (fromFiber_toFiber q)⟩

/-- Patches cover. -/
public theorem covering [Algebra.Smooth K A] {a : ι → Axis A}
    (ax : AxisCoordinates K A t a) (x : A →ₐ[K] ℂ) :
    ∃ (c : CoordinatePatch K t) (z : c.s), c.p z = x ∧ ContractibleSpace c.s := by
  obtain ⟨b, hb⟩ := ax.basis
  obtain ⟨c, z, hx⟩ := patches (RingHom.finitePresentation_algebraMap.mpr inferInstance)
    (.of_basis inferInstance b hb) x
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp c.isOpen z z.property
  have mem := Metric.mem_ball_self (x := z.val) hr
  exact ⟨c.shrink _ Metric.isOpen_ball sub, ⟨z, mem⟩, hx,
    (convex_ball z.val r).contractibleSpace ⟨_, mem⟩⟩

lemma slice (x : A →ₐ[K] ℂ) (a : Axis A) {σ} (hσ : a.const.comp σ = algebraMap K A)
    {P : (A →ₐ[K] ℂ) → Prop} (hP : ∀ᶠ q in nearPt x, P q) :
    ∀ᶠ w in 𝓝 (x a.t), ∃ q : A →ₐ[K] ℂ,
      P q ∧ q a.t = w ∧ q.toRingHom.comp a.const = x.toRingHom.comp a.const := by
  let := a.const.toAlgebra
  let := (x.toRingHom.comp a.const).toAlgebra
  obtain ⟨c, z, hz⟩ := patches (K := a.B) a.fp
    (a.ét.formallyEtale.formalChart_polynomial Polynomial.X (by simp))
    { x.toRingHom with commutes' := fun _ => rfl }
  have eq (r : A) : c.pt z r = x r := DFunLike.congr_fun hz r
  let f : ℂ → Unit → ℂ := fun w _ => w
  have hf : Tendsto f (𝓝 (x a.t)) (𝓝 z.val) := by
    apply tendsto_pi_nhds.mpr
    intro i
    rw [← eq, show c.pt z a.t = z.val i from congrFun (c.coord z.property) i]
    exact tendsto_id
  have eqB w (r : a.B) : c.pt (f w) (a.const r) = x (a.const r) :=
    (c.pt (f w)).commutes r
  let q (w) : A →ₐ[K] ℂ :=
    { (c.pt (f w)).toRingHom with
      commutes' := by
        intro r
        change c.pt _ _ = _
        rw [← x.commutes r, ← hσ]
        exact eqB w _ }
  have hq : Tendsto q (𝓝 (x a.t)) (nearPt x) := by
    refine tendsto_comap_iff.mpr (tendsto_pi_nhds.mpr fun r => ?_)
    rw [← eq r]
    exact ((c.hol r z z.property).continuousAt.tendsto).comp hf
  filter_upwards [hq.eventually hP, hf.eventually (c.isOpen.eventually_mem z.property)]
    with w hw hmem
  exact ⟨q w, hw, congrFun (c.coord hmem) (), RingHom.ext (eqB w)⟩

open Function in
/-- Around a point of the patch, varying its i-th coordinate keeps us in the patch
with all base functions of the i-th axis constant. -/
public theorem CoordinatePatch.freeze [DecidableEq ι] (c : CoordinatePatch K t) {a : ι → Axis A}
    (ax : AxisCoordinates K A t a) {z} (hz : z ∈ c.s) (i : ι) :
    ∀ᶠ w in 𝓝 (z i),
      update z i w ∈ c.s ∧ c.pt (update z i w) (a i).t = w ∧
      (c.pt (update z i w)).toRingHom.comp (a i).const =
        (c.pt z).toRingHom.comp (a i).const := by
  obtain ⟨_, h⟩ := ax.factor i
  have sl := slice (c.pt z) (a i) h (c.openImage hz)
  have self : c.pt z (a i).t = z i :=
    (congrArg _ (ax.self i)).trans (congrFun (c.coord hz) i)
  rw [self] at sl
  filter_upwards [sl] with w hw
  obtain ⟨q, ⟨mem, eq⟩, wi, const⟩ := hw
  have e : q ∘ t = update z i w := by
    ext j
    by_cases hj : j = i
    · rw [hj, update_self, comp_apply, ← ax.self, wi]
    · rw [update_of_ne hj]
      refine Eq.trans ?_ (congrFun (c.coord hz) j)
      obtain ⟨r, er⟩ := ax.other i j hj
      rw [comp_apply, comp_apply, ← er]
      exact DFunLike.congr_fun const r
  rw [← e, eq]
  exact ⟨mem, wi, const⟩

end Patches
end OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin
end
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin

open Filter _root_.Topology
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.IteratedPeriods FieldDifferentials
open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber

variable {K A : Type} [Field K] [Algebra K ℂ] [CommRing A] [Algebra K A]
  {ι : Type} [Fintype ι] {t : ι → A}
  {n : Type} [DecidableEq n] [Fintype n]
  {Z Y : Cell (SchFT A)} {d : ℤ}

open Cell

@[expose] public def ConnectionEquation (c : CoordinatePatch K t) (e : n → Y.HN d)
    (b : Y.probeB c.probe ℂ d) (z : c.s) (v : n → ℂ) : Prop :=
  ∑ k, v k • Y.periodN (c.p z).toRingHom d (e k) = Y.evB ℂ d c.probe z rfl b

variable {c : CoordinatePatch K t} {v : (ι → ℂ) → n → ℂ}

omit [DecidableEq n] in
lemma ConnectionEquation.move {e : n → Y.HN d} (b) (st : Stable Y d c.probe)
    {D : Type} [TopologicalSpace D] [ContractibleSpace D] (f : C(D, c.s))
    (u : D → n → ℂ)
    (x : Y.probeB (c.probe.comp f) ℂ d)
    (hx : ∀ w, Y.evB ℂ d (c.probe.comp f) w rfl x =
      ∑ k, u w k • Y.periodN (c.p (f w)).toRingHom d (e k))
    (z w : D) :
    ConnectionEquation c e b (f z) (u z) → ConnectionEquation c e b (f w) (u w) := by
  let y := Y.resB ℂ d (c.probe.comp f) c.probe f (fun _ => rfl) b
  have eq (a) : Y.evB ℂ d (c.probe.comp f) a rfl x =
      Y.evB ℂ d (c.probe.comp f) a rfl y ↔ ConnectionEquation c e b (f a) (u a) := by
    rw [ConnectionEquation, hx, evB_resB]
    rfl
  exact fun hz => (eq w).mp (st f z w x y ((eq z).mpr hz))

section Derivatives

open TopologicalSpace Metric Function

variable [Geo.Comparison] [Betti.AnRegular]
    {a : ι → Axis A}
    (ax : AxisCoordinates K A t a)
    {J : Type} [SmallCategory J] {W : Cell J} {F : J ⥤ SchFT A}
    (smooth : ∀ j, Smooth (F.obj j).π)
    (stability : Stable (W.map F) d c.probe)
    {e : n → (W.map F).HN d} {m : ι → Matrix n n A}
    (coeff : ∀ i j, (a i).op W F d (e j) = ∑ k, m i k j • e k)

include ax smooth stability coeff

omit [DecidableEq n] in
/-- Step one initial vector of de Rham coefficients in one coordinate
direction, matching flat sections (including 0). -/
public lemma coordinate_solution [DecidableEq ι] {z} (hz : z ∈ c.s) (i : ι) (v : n → ℂ) :
    ∃ g, g (z i) = v ∧
      HasDerivAt g (- (((m i).map (c.pt z)).mulVec v)) (z i) ∧
      ∀ᶠ w in 𝓝 (z i), ∃ hw, ∀ b,
        ConnectionEquation c e b ⟨z,hz⟩ v → ConnectionEquation c e b ⟨update z i w,hw⟩ (g w) := by
  let p (u) := (c.pt (update z i u)).toRingHom
  have hol (r u) (hu : update z i u ∈ c.s) : AnalyticAt ℂ (fun w => p w r) u :=
    (c.hol r _ hu).comp (OAI.Analysis.analyticAt_update ..)
  obtain ⟨ρ, hρ, sub, solve⟩ := OAI.Analysis.ODE.Linear.matrix
    (fun k l w => p w (m i k l)) (fun _ _ => hol _ _ (by simpa)) _ (c.freeze ax hz i)
  obtain ⟨g, init, dg⟩ := solve v

  -- Lift the horizontal solution to Betti.
  let U : Opens ℂ := ⟨ball (z i) ρ, isOpen_ball⟩
  have mem : z i ∈ U := mem_ball_self hρ
  have : ContractibleSpace U := (convex_ball _ ρ).contractibleSpace ⟨_, mem⟩
  let b : EtaleCoordinateDisk (a i) U :=
    { eval := fun u => p u
      κ := _
      base := fun u => (sub u.property).2.2
      coord := fun u => (sub u.property).2.1
      hol :=
        { toFun := fun r => HolFunc.mk _ (fun _ hu => hol r _ (sub hu).1)
          map_zero' := HolFunc.ext fun u => map_zero (p u)
          map_one' := HolFunc.ext fun u => map_one (p u)
          map_add' := fun _ _ => HolFunc.ext fun u => map_add (p u) _ _
          map_mul' := fun _ _ => HolFunc.ext fun u => map_mul (p u) _ _ }
      eval_hol := fun _ => RingHom.ext fun _ => rfl }
  obtain ⟨x, hx⟩ := b.exists_flatSection F smooth W d e (m i) (coeff i) g (fun l u => dg l u u.property)
  let f : C(U, c.s) :=
    ⟨fun u => ⟨_, (sub u.property).1⟩,
      by
        have uc : Continuous (fun u : U => update z i u.val) :=
          continuous_const.update i continuous_subtype_val
        exact uc.subtype_mk _⟩
  refine ⟨flip g, funext init, hasFDerivAtFilter_pi'.mpr fun k => ?_, ?_⟩
  · have deriv := dg k (z i) mem
    simp only [init, p, update_eq_self] at deriv
    exact deriv
  filter_upwards [U.isOpen.eventually_mem mem] with w hw
  refine ⟨(sub hw).1, fun b h => ConnectionEquation.move b stability f _ x hx ⟨_, mem⟩ ⟨w, hw⟩ ?_⟩
  rwa [show f ⟨_,mem⟩ = ⟨z,hz⟩ from Subtype.ext (update_eq_self i z), funext init]

end Derivatives

public lemma stable_of_stiff {T : Type} [TopologicalSpace T] {p : C(T, (Sp A).pt ℂ)}
    (h : Y.Stiff (SFT.anOver _) p) (d : ℤ) :
    Stable Y d p := by
  intro D _ _ g u v a b eq
  let q : Path.Homotopic.Quotient u v := .mk (PathConnectedSpace.somePath _ _)
  exact (h.tr_map_ev ℂ d g q a).symm.trans
    ((congrArg _ eq).trans (h.tr_map_ev ℂ d g q b))
end OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin
