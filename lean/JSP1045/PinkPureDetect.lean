/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Pink/

AtomTests.lean and QuotientMap.lean
Changes: use the actual differentials of a fixed finite family of domain
morphisms in place of the relative Hodge kernel. No quotient models needed.
-/

import OAI.AlgebraicGeometry.ZilberPink.Pink.PrimeSeed
import OAI.AlgebraicGeometry.ZilberPink.Pink.LinearCharts
import OAI.AlgebraicGeometry.ZilberPink.Pink.IntegralNeat

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain Hodge
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology
attribute [local instance 100] LieRing.ofAssociativeRing

structure PrimeArrow (m : PointedDomain) where
  target : PointedDomain
  prime : target.Prime
  f : m.Hom target

variable {m : PointedDomain}

private lemma unip_kernel {x : m.dom} {X : m.P.lie} (b : X ∈ black x)
    (h : ∀ a : PrimeArrow m, a.f.φ.d X = 0) :
    X ∈ m.P.unipRad.skin := by
  apply (m.h x).adj.internal.mem_of_proj
  intro i
  by_cases z : i = (0,0)
  · rw [(m.h x).adj.internal.proj_eq_zero_of_mem_part b (by simp [z])]
    exact zero_mem _
  by_contra w
  obtain ⟨n,f,r,e,t⟩ := (m.D.varnish x.val).detect_prime (m.D.frost x.val) z
    ((m.h x).adj.internal.proj_mem i X) w
  have q (s) : n.h n.pt s = f (m.h x s) := by rw [e]; rfl
  obtain ⟨φ,hφ,_⟩ := PointedDomain.Hom.of_injective f x n.pt (fun s => (q s).symm) r.inj
  have k : f.d.toLinearMap X = 0 := by rw [← hφ]; exact h ⟨n,r,φ⟩
  exact t (((m.h x).adj.internal.proj_natural (n.h n.pt).adj.internal
    ((m.h x).map_adj_piece f _ q) i X).symm.trans (by rw [k,map_zero]))

theorem finite_prime_arrows (m : PointedDomain) :
    ∃ (I : Type) (_ : Fintype I) (a : I → PrimeArrow m),
      ∀ (x : m.dom) (X : black x), (∀ i, (a i).f.ray x X = 0) →
        X.val ∈ m.P.unipRad.skin := by
  let S : Set (Submodule ℂ m.P.lie) := {L | ∃ (I : Type) (_ : Fintype I)
    (a : I → PrimeArrow m), ∀ X, X ∈ L ↔ ∀ i, (a i).f.φ.d X = 0}
  obtain ⟨L,⟨I,fi,a,ha⟩,u⟩ := wellFounded_lt.has_min S ⟨⊤,Empty,inferInstance,Empty.elim,by simp⟩
  refine ⟨I,fi,a,fun x X h => unip_kernel X.property (fun b => ?_)⟩
  have k : X.val ∈ L := (ha _).mpr (fun i => congrArg Subtype.val (h i))
  let c : Option I → PrimeArrow m := fun i => i.elim b a
  have e : L ⊓ LinearMap.ker b.f.φ.d.toLinearMap ∈ S := by
    refine ⟨Option I,inferInstance,c,fun Y => ?_⟩
    rw [Submodule.mem_inf,LinearMap.mem_ker,ha]
    exact ⟨fun p i => by cases i; exact p.2; exact p.1 _,fun t => ⟨fun i => t (some i),t none⟩⟩
  exact ((inf_le_left.eq_of_not_lt (u _ e)).ge k).2

variable {I : Type} [Fintype I]

structure SeparatesRays (a : I → PrimeArrow m) : Prop where
  detect (x : m.dom) (X : black x) (h : ∀ i, (a i).f.ray x X = 0) : X = 0

theorem separates_rays (r : m.P.Red) :
    ∃ (I : Type) (_ : Fintype I) (a : I → PrimeArrow m), SeparatesRays a := by
  obtain ⟨I,fi,a,ha⟩ := finite_prime_arrows m
  refine ⟨I,fi,a,⟨fun x X h => Subtype.ext ?_⟩⟩
  have he := ha x X h
  rw [m.P.red_iff.mp r,QGrp.QSub.skin_bot,Submodule.mem_bot] at he
  exact he

theorem small_prime_levels (a : I → PrimeArrow m) :
    ∃ (K : m.Level) (L : ∀ i, (a i).target.Level),
      DefinedOver.LevelNeat K.val ∧ (∀ i, (a i).target.IntegralNeat (L i)) ∧
      ∀ i, ∀ g ∈ m.Gamma K, (a i).f.φ g ∈ (a i).target.Gamma (L i) := by
  choose L hL using fun i => (a i).target.exists_crisp (a i).prime.centerless
  have h : (⋂ i, (a i).f.φ.af ⁻¹' ((L i).val : Set (a i).target.P.af)) ∈ 𝓝 1 := by
    apply iInter_mem.mpr
    intro i
    apply (a i).f.φ.continuous_af.continuousAt.preimage_mem_nhds
    rw [QGrp.Hom.af_one]
    exact QGrp.Level.nhds _
  obtain ⟨K,hk,sub⟩ := QGrp.exists_small_neat h
  refine ⟨K,L,hk,hL,fun i g hg => ?_⟩
  obtain ⟨a₀,b,c⟩ := (mem_Gamma g).mp hg
  have d : (a i).f.φ.af (m.P.diag ⟨g,b⟩) ∈ (L i).val := mem_iInter.mp (sub c) i
  rw [(a i).f.φ.af_diag] at d
  exact (mem_Gamma _).mpr ⟨(a i).f.moves a₀,((a i).f.φ.pts ℚ ⟨_,b⟩).property,d⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.finite_prime_arrows
#print axioms JSP1045.PinkBridge.separates_rays
#print axioms JSP1045.PinkBridge.small_prime_levels
