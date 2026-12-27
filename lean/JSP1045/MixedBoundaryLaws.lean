/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Pink/BoundaryLaws.lean
Changes for JSP1045. Redirect imports to the local real-component proof and its dependents.
-/
module

import JSP1045.MixedThinExponential
import OAI.AlgebraicGeometry.ZilberPink.Pink.BoundaryCriteria
import JSP1045.MixedSpecialSingleton
import OAI.AlgebraicGeometry.ZilberPink.Pink.QuotientComponentPair
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.InitialConditions

/-!
# Supply boundary facts
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG

attribute [local instance 100] LieRing.ofAssociativeRing

open PointedDomain QuotientComponent

theorem needsProof : Boundary.Needs where
  prime := prime_of_nice
  jac := input_of_seeds
  relations s {A B K L} _ _ d := by
    let p := A.chunk s K
    let q := B.chunk s L
    let c := p.pair q
    let l := p.left q
    refine ⟨{Z | c.Special Z ∧ width Prod.fst Z ≤ d}, c.countable_special.mono
      (fun _ h => h.1),?_,?_⟩
    · rintro Z ⟨h,w⟩
      refine ⟨h.zc,fun x => ?_,subset_antisymm ?_ (zcl_minimal (fun _ a => a.1) h.zc)⟩
      · rcases ({y | (x,y) ∈ Z}).eq_empty_or_nonempty with e|⟨y,m⟩
        · rw [e,dimZ_empty]; exact d.zero_le
        refine (dimZ_mono ?_).trans ((dimZ_image_le morph_snd _).trans
          ((l.dim_fiber h (show x ∈ _ from ⟨(x,y),m,rfl⟩)).le.trans w))
        exact fun y hy => ⟨(x,y),⟨hy,rfl⟩,rfl⟩
      · apply h.cm_dense.ge.trans
        apply zcl_mono
        rintro z ⟨hz,t⟩
        obtain ⟨u,rfl⟩ := c.surj z
        have hu := (c.cm u).mp t
        exact ⟨hz, ⟨_,(l.sq u),hu.push _ _ (l.hom.hue u)⟩,
          ⟨_,(p.right q).sq u,hu.push _ _ ((p.right q).hom.hue u)⟩⟩
    · intro x y t
      let z : c.m.dom := pairPt x y
      refine ⟨_, ⟨c.special_dot z, ?_⟩, c.mem_dot z⟩
      rw [l.width_dot]
      exact Hodge.thin_bound _ (c.m.D.varnish z.val).shape.types
        ((A.left B).hue z) ((A.right B).hue z) t
