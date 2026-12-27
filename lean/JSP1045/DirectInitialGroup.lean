/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/DegreeEstimates/InitialGroup.lean
Changes for JSP1045. Adapted to the direct arithmetic argument in DegreeEstimates.Direct.
The input uses analytic rigidity in a chart and no density of CM points.
-/

import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Individual
import JSP1045.ArithAreaGroup
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ShortInvariant
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Tile

import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.FixesTensor

/-!
# The first areaGroup

For an individual question, find an area modeling the optimum,
reaching the desired open, of cost the optimum complexity.
Also choose a tensorDetector for its generic MT.
-/


noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open ReturnEstimates Set AG MumfordTate Filter _root_.Topology

abbrev Question := OptimizationInput

namespace Question
variable (q : Question)

/-- Indices with exists_legendre coordinates. -/
abbrev a := q.T.iext q.r q.J

/-- Indices in the expression. -/
abbrev d := FI.of (q.e.idx q.X.n)

abbrev Col := q.d → ℤ

abbrev π : q.T.ipow q.r → q.a := Sum.inl

abbrev G := sym q.X q.π q.j

abbrev Zq := area q.X q.π q.j

abbrev price := complexity q.Z

structure InitialEstimate (σ : Root q.a) (x : q.Space) (v : q.Col) : Prop where
  area : InArea q.X q.π q.j σ x
  models : σ.hull x = q.Z
  tensorDetector : TensorDetector (q.G σ x) q.e v

structure First (σ : Root q.a) (x : q.Space) (v : q.Col) : Prop
    extends q.InitialEstimate σ x v where
  size : σ.Size q.price q.price
  reaches : x ∈ q.O
  min (w : q.Col) : TensorDetector (q.G σ x) q.e w → ‖v‖ ≤ ‖w‖ + 1

variable {q} {σ : Root q.a} {x : q.Space} {v : q.Col}

lemma InitialEstimate.mem (a : q.InitialEstimate σ x v) : x ∈ q.Z :=
  a.models ▸ σ.mem_hull a.area.mem

lemma InitialEstimate.repoint (a : q.InitialEstimate σ x v) {y} (hy : y ∈ q.Zq σ x) :
    q.InitialEstimate σ y v :=
  ⟨a.area.repoint hy, (area_hull_eq hy).trans a.models,
   by rw [G, sym_repoint hy]; exact a.tensorDetector⟩

lemma InitialEstimate.le (a : q.InitialEstimate σ x v) :
    (q.X.V.fiber (q.mark x)).mt ≤ q.G σ x :=
  le_sym a.area.self

lemma InitialEstimate.keeps (a : q.InitialEstimate σ x v) :
    FixesTensor (q.X.V.fiber (q.mark x)).mt q.e v :=
  fun g hg => a.tensorDetector.keeps g (a.le hg)

/-- A motion with a local analytic section along the modelled subvariety.
Both ranks use the flag at the centre, even when its own MT group drops. -/
def Rigid (v : Question) : Prop :=
  ∀ {ι : Type} [Fintype ι] {U : Set (ι → ℂ)} {a : ι → ℂ} {f : (ι → ℂ) → v.Space}
    {x : v.Space} {σ : Root v.a} {N : Subgroup (GL v.X.n ℂ)},
    IsOpen U → IsConnected U → a ∈ U → AnalyticOnNhd ℂ f U →
    f '' U ⊆ v.Y → MapsTo f U v.sector → f a = x →
    InArea v.X v.π v.j σ x → σ.hull x = v.Z →
    (∃ g : v.Space → ι → ℂ, AnalyticAt ℂ g x ∧ g x = a ∧
      ∀ᶠ y in 𝓝[v.Z] x, f (g y) = y) →
    v.G σ x ≤ N → DefinedOver ℚ (SetLike.coe N) →
    (∀ s ∈ U, (v.X.V.fiber (v.mark (f s))).mt ≤ N) →
    dimZ v.Z + orbitRank (tangent N) (v.X.V.fiber (v.mark x)).F ≤
      Module.finrank ℂ (fderiv ℂ f a).range +
        orbitRank (tangent (v.G σ x)) (v.X.V.fiber (v.mark x)).F →
    AG.zcl (f '' U) = v.Z ∧ orbitRank (tangent N) (v.X.V.fiber (v.mark x)).F ≤
      orbitRank (tangent (v.G σ x)) (v.X.V.fiber (v.mark x)).F

structure DirectRequest (v : Question) (b : ℕ) : Prop where
  good : v.X.Good
  base : v.X.base = v.T.base v.r
  safe : Safe v.X b
  sweep : MumfordTate.HasDetector v.X v.e
  stock : stock v.e ≤ b
  size : v.X.Size b
  card : Fintype.card v.J ≤ b
  cost : v.n ≤ b
  input : v.T.IntInput v.n v.Y
  subY : v.Z ⊆ v.Y
  irr : ZI v.Z
  closed : ZC v.Z
  defined : Defined v.Z
  point : v.z ∈ v.Z ∩ v.sector
  mem : v.z ∈ v.O
  isOpen : IsOpen v.O
  rigid : v.Rigid

namespace DirectRequest
variable {b : ℕ} (h : q.DirectRequest b)
include h

lemma sub : q.Z ⊆ q.T.space q.r q.J := h.subY.trans h.input.subset

theorem first : ∃ σ x v, q.First σ x v := by
  obtain ⟨σ,hz,hs⟩ := exists_represents h.closed h.irr h.defined
  have freq := hz.inArea h.good (π := q.π) Sum.inl_injective
    (by rw [h.base]; exact h.sub) h.point.1 (j := q.j) h.point.2
  obtain ⟨x,⟨a,e⟩,hx⟩ := (freq.and_eventually (h.isOpen.eventually_mem h.mem)).exists
  let S := norm '' {v | TensorDetector (q.G σ x) q.e v}
  have ne : S.Nonempty := by
    obtain ⟨_,_,hy⟩ := attains_sym h.good a
    unfold S G; rw [← hy]; exact Set.Nonempty.image _ (h.sweep.exists_detector _)
  have bb : BddBelow S := ⟨0, by rintro _ ⟨w,-,rfl⟩; exact norm_nonneg _⟩
  obtain ⟨_,⟨v,hv,rfl⟩,k⟩ := exists_lt_of_csInf_lt ne (lt_add_one _)
  exact ⟨σ,x,v,⟨a,e,hv⟩,hs,hx,fun w hw =>
    k.le.trans (add_le_add_left (csInf_le bb ⟨w,hw,rfl⟩) _)⟩

end DirectRequest
end Question
end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct
