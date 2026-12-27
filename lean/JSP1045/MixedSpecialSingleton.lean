/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Pink/SpecialSingleton.lean
Changes for JSP1045. Redirect imports to the local real-component proof and its dependents.
-/
module

public import JSP1045.MixedComponentClosure

/-!
# Singleton criterion
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuotientComponent
open PointedDomain
variable {s : System} {Y : Type} [Var Y] (p : QuotientComponent s Y)

lemma cm (x) : p.Special {p.π x} ↔ (p.m.h x).Toric := by
  constructor
  · rintro ⟨n,f,e⟩
    obtain ⟨y,t⟩ := n.exists_toric
    obtain ⟨g,h,rfl⟩ := (p.fiber (f.onDom y) x).mp (e.le ⟨y,rfl⟩)
    exact (toric_act _ h.1 (p.m.Gamma_rat p.K h)).mp (t.push _ _ (f.hue y))
  · intro h
    have k := p.special_dot x
    rwa [dot,spot_toric h,image_singleton] at k

lemma Special.cm_dense {p : QuotientComponent s Y} {A} (h : p.Special A) :
    zcl {y ∈ A | p.Special {y}} = A := by
  refine subset_antisymm (zcl_minimal (fun _ h => h.1) h.zc) ?_
  obtain ⟨n,f,rfl⟩ := h
  rintro _ ⟨x,rfl⟩
  by_contra k
  obtain ⟨y,t,c⟩ := reach_toric (fun x => (p.hol _).comp (f.hol x)) zc_zcl.compl ⟨x,k⟩
  exact c (subset_zcl ⟨⟨_,rfl⟩,(p.cm _).mpr (t.push _ _ (f.hue y))⟩)
