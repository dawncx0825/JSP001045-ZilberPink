/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/LogBundle/Filtration.lean
Changes for JSP1045. Specialize to cells on smooth affine parameter spaces.
-/
import JSP1045.MarkLogFlag
import JSP1045.MarkLogBundle
import JSP1045.MarkLogIdentify

noncomputable section
namespace JSP1045.BettiFrame.LogModel
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell Geo Function Groups Matrix
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems

attribute [local irreducible] coh cohNat Cx.Hom.H
  DiffSpace.derived DiffSpace.derivedF DiffSpace.incF

variable {A : Type} [CommRing A] {n : Type} [DecidableEq n] [Fintype n]
    {Z : Cell (SchFT A)} {i : ℤ} {X : Cell (SNC A)}
    {t : A →+* ℂ} {b : Basis n ℚ (Z.HB (Sp.pt t) ℚ i)}
    {m : MHS n} [Mixed]

def fdMap {K : Type} [Field K] (Y : Cell (SNC K)) (i p : ℤ) :
    FH Y p i →ₗ[K] (inside Y).HD i := Y.fromLog i ∘ₗ inc Y p i

lemma read_FD {K : Type} [Field K] (σ : K →+* ℂ)
    (Y : Cell (SNC K)) (i p : ℤ) (x : (inside Y).HD i) :
    x ∈ (inside Y).FD i p ↔ ∃ y, fdMap Y i p y = x :=
  Y.sn_mem_FD σ i p x

omit [Mixed] in
private lemma span_transfer {K : Type} [Field K] (σ : K →+* ℂ) (τ : A →+* K)
    (h : σ.comp τ = t) {L R V : Type} {D : Type*}
    [AddCommGroup L] [Module A L] [AddCommGroup R] [Module K R]
    [AddCommGroup D] [Module K D] [AddCommGroup V] [Module ℂ V]
    (a : L →ₗ[A] Z.HN i) (d : R →ₗ[K] D)
    (P : D →ₛₗ[σ] V) (g : Z.HB (Sp.pt t) ℂ i ≃ₗ[ℂ] V)
    {z : L → R} (hz : IsBC τ z)
    (r : ∀ x, P (d (z x)) = g (Z.periodN t i (a x))) :
    d.range.spanMap P = (a.range.spanMap (Z.periodN t i)).map g.toLinearMap := by
  let : RingHomCompTriple τ σ t := ⟨h⟩
  have e : (P.comp d).comp hz.linearMap = (g.toLinearMap.comp (Z.periodN t i)).comp a :=
    LinearMap.ext r
  have b : IsBC τ hz.linearMap := hz
  rw [← Submodule.map_top, ← Submodule.map_top, ← Submodule.spanMap_eq_map,
    ← Submodule.spanMap_eq_map a, ← Submodule.spanMap_eq_map g.toLinearMap,
    Submodule.spanMap_spanMap, Submodule.spanMap_spanMap,
    Submodule.spanMap_spanMap, ← e, ← Submodule.spanMap_spanMap hz.linearMap, b.spanMap_top]

lemma fiber_span {K : Type} [Field K] (σ : K →+* ℂ) (τ : A →+* K) (h : σ.comp τ = t)
    (p : ℤ) (Y : Cell (SchFT K)) {f : Along Y Z (Sp.map τ)}
    (c : f.IsCart) (hm : FitsMHS _ b m)
    {L : Type} [AddCommGroup L] [Module A L] (a : L →ₗ[A] Z.HN i)
    {R : Type} [AddCommGroup R] [Module K R]
    (d : R →ₗ[K] Y.HD i) (fd : ∀ x, x ∈ Y.FD i p ↔ ∃ y, d y = x)
    {z : L → R} (hz : IsBC τ z)
    (r : ∀ x, Y.fromN i (f.pullN i (a x)) = d (z x)) :
    m.F p = (a.range.spanMap (Z.periodN t i)).comap (PeriodBounds.GeometricFamilies.betti b) := by
  let q := hol_pt_comp h
  let g := c.pullBEquiv ℂ i q
  have he : Y.FD i p = d.range := Submodule.ext fd
  have k : Y.F σ i p = (a.range.spanMap (Z.periodN t i)).map g.toLinearMap := by
    rw [F,he]
    have hr (x) : Y.period σ i (d (z x)) = g (Z.periodN t i (a x)) := by
      rw [show ⇑g = f.pullB ℂ i q from rfl, ← period_along, periodN_field, r]
    exact span_transfer (Z := Z) (i := i) (V := Y.HB (Sp.pt σ) ℂ i) (D := Y.HD i)
      σ τ h a d (Y.period σ i) g hz hr
  rw [(hm σ f q c).2 p, k]
  let T := a.range.spanMap (Z.periodN t i)
  change ((T.map g.toLinearMap).comap g.toLinearMap).comap
    (PeriodBounds.GeometricFamilies.betti b) = _
  rw [Submodule.comap_map_eq_of_injective g.injective]

lemma blade_field (e : Z ≅ inside X) (p : ℤ) (s : FilteredBundle X)
    {K : Type} [Field K] (σ : K →+* ℂ) (τ : A →+* K) (h : σ.comp τ = t)
    (hm : FitsMHS _ b m) :
    m.F p = ((blade X e i p).spanMap (Z.periodN t i)).comap (PeriodBounds.GeometricFamilies.betti b) := by
  obtain ⟨f,c,r⟩ := model_fiber e i τ
  refine fiber_span σ τ h p (inside (outer X τ)) c hm (enter X e i ∘ₗ inc X p i)
    (fdMap (outer X τ) i p) (read_FD σ _ i p) (s.filtered τ p i) ?_
  intro x
  exact (r (inc X p i x)).trans (congrArg ((outer X τ).fromLog i) (s.square τ p i x))

/-- A projector in algebraic frame coordinates, computing F in every fiber. -/
lemma visor [Algebra ℚ A] [IsRegularRing A] (s : FilteredBundle X)
    (e : Z ≅ inside X) (d : Basis n A (Z.HN i)) (p : ℤ) :
    ∃ M : Matrix n n A, IsIdempotentElem M ∧
      ∀ {t : A →+* ℂ} {b : Basis n ℚ (Z.HB (Sp.pt t) ℚ i)} {P : GL n ℂ} {m : MHS n},
        FitsPeriod _ b d P → FitsMHS _ b m →
          m.F p = (P.val * M.map t).mulVecLin.range := by
  obtain ⟨M, h, r⟩ := represents e s d p
  refine ⟨M, h, fun per hm => ?_⟩
  rw [blade_field e p s (.id ℂ) _ (RingHom.id_comp _) hm, r, image_span per]

theorem panel_projector [LogFam.EvalFacts] {H : Hall} {C : Cell (SchFT H.A)}
    {q : ℕ} [Fact q.Prime] {u : Marking H n C i} {d : Basis n H.A (C.HN i)}
    {P : Panel q H n} (hZ : Compatible C) (h : u.DefinesPeriodFrame d P)
    (a : ℤ) : ∃ M, P.Projector a M := by
  obtain ⟨X,⟨e⟩⟩ := hZ
  have := IsRegularRing.of_smooth H.E H.A
  obtain ⟨M, q, r⟩ := visor (filtered X) e.symm d a
  exact ⟨M, q, fun s => r (t := H.eval s) (h.period s) (h.mhs s)⟩

end JSP1045.BettiFrame.LogModel
#print axioms JSP1045.BettiFrame.LogModel.panel_projector
