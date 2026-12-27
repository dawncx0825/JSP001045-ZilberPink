/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodRelations/UniformMeasurement/Calibration.lean
Changes for JSP1045. Restrict to analytic period derivatives on the
smooth interior. Separate the local calculus from absolute comparisons,
arithmetic realizations and logarithmic compactification.
-/
module
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.UniformMeasurement.Calibration

open Betti
open AlgebraicGeometry Set Topology
open scoped unitInterval

/-! ## Local charts -/

section
variable {Y : Type} [TopologicalSpace Y]
variable {S : Scheme.{0}} (L : Cell (SFT S)) (p : C(Y, S.pt ℂ))
variable (R : Type) [Ring R] (n : ℤ)

@[expose] public section

/-- Cohomology on the part lying over an open set. -/
abbrev Total (U : Set Y) := L.probeB (p.restrict U) R n

abbrev value (U : Set Y) (y : Y) (hy : y ∈ U) :
    Total L p R n U →ₗ[R] L.HB (p y) R n :=
  L.evB R n (p.restrict U) ⟨y,hy⟩ rfl

abbrev restrict {U V : Set Y} (i : V ⊆ U) :
    Total L p R n U →ₗ[R] Total L p R n V :=
  L.resB R n _ _ (.inclusion i) (fun _ => rfl)

/-- Charts shrinking inside arbitrary neighborhoods. The chart identifications
themselves come from classes on the chart open. A class over the larger
neighborhood restricts on the chart open to the chart class for its value.
Thus, besides the charts: transitions locally constant; agreement at a
fiber means agreement as germs. -/
def Charts : Prop :=
  ∀ (y : Y) (U : Set Y), IsOpen U → ∀ hy : y ∈ U,
    ∃ (V : Set Y) (hyV : y ∈ V) (i : V ⊆ U)
      (extend : L.HB (p y) R n →ₗ[R] Total L p R n V),
      IsOpen V ∧
      (∀ z hz, Function.Bijective ((value L p R n V z hz) ∘ extend)) ∧
      (∀ m, value L p R n V y hyV (extend m) = m) ∧
      (∀ a, extend (value L p R n U y hy a) = restrict L p R n i a)

lemma value_restrict {U V : Set Y} (i : V ⊆ U) (y : Y) (hy : y ∈ V) (a) :
    value L p R n V y hy (restrict L p R n i a) =
      value L p R n U y (i hy) a :=
  L.evB_resB ..

/-- In particular the chart identifications match the transport. -/
lemma tr_value (h : L.Stiff (SFT.anOver S) p) (U : Set Y)
    (y z : U) (q : Path y z) (a) :
    h.tr R n (.mk (q.map continuous_subtype_val)) (value L p R n U y y.prop a) =
      value L p R n U z z.prop a :=
  h.tr_map_ev R n ⟨_,continuous_subtype_val⟩ (.mk q) a
end

/-! ### Proof

A shrinking `V` of the neighborhood factors through a compact collapsible
space. Then we may use stiffness to build the chart.

This avoids needing the base itself to have collapsible compact
neighborhoods. Use a contraction of a neighborhood N; take compact K
inside it and map a compact cone over K into N.
-/

lemma factor_cone [T2Space Y] [LocallyCompactSpace Y] [StronglyLocallyContractibleSpace Y]
    (y : Y) (U : Set Y) (hu : U ∈ 𝓝 y) :
    ∃ (V : Set Y) (i : V ⊆ U), IsOpen V ∧ y ∈ V ∧
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : CompactSpace T) (_ : T2Space T)
      (f : C(V,T)) (g : C(T,U)) (a : T),
      Collapses a ∧ ∀ v, g (f v) = inclusion i v := by
  obtain ⟨N,⟨hn,cn⟩,hnu⟩ := (contractible_basis y).mem_iff.mp hu
  change N ⊆ U at hnu
  obtain ⟨K,hk,hkn,ck⟩ := LocallyCompactSpace.local_compact_nhds y N hn
  obtain ⟨x,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic _).mp cn
  -- Cone as a compact space of paths in N. Initial segments ending earlier
  -- stay in the space and shrink to the constant path.
  let path : C(K × I,C(I,N)) := .curry
    ⟨fun (p : (K × I) × I) => H.symm (p.1.2 * p.2,inclusion hkn p.1.1), by fun_prop⟩
  have path_apply k s t : path (k,s) t = H.symm (s * t,inclusion hkn k) := rfl
  let T := ↥(range path)
  let a : T := ⟨.const I x,(by
    refine ⟨(⟨y,mem_of_mem_nhds hk⟩,0), ContinuousMap.ext fun t => ?_⟩
    rw [path_apply]
    simp)⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let V := interior K
  have i : V ⊆ U := interior_subset.trans (hkn.trans hnu)
  let f : C(V,T) :=
    ⟨fun v => ⟨path (inclusion interior_subset v,1),mem_range_self _⟩, by fun_prop⟩
  let g : C(T,U) := ⟨fun p => inclusion hnu (p.val 1), by unfold T; fun_prop⟩
  refine ⟨V,i,isOpen_interior, mem_interior_iff_mem_nhds.mpr hk, T,inferInstance,
    isCompact_iff_compactSpace.mp (isCompact_range path.continuous), inferInstance, f,g,a,?_,?_⟩
  · let clip : C(I × T,C(I,N)) := .curry
      ⟨fun p => p.1.2.val (unitInterval.symm p.1.1 * p.2), by unfold T; fun_prop⟩
    have clips : ∀ z, clip z ∈ range path := by
      rintro ⟨s,_,⟨k,t⟩,rfl⟩
      refine ⟨(k,t * unitInterval.symm s),ContinuousMap.ext fun r => ?_⟩
      change _ = path (k,t) (unitInterval.symm s * r)
      rw [path_apply,path_apply,mul_assoc]
    refine Collapses.iff_exists.mpr ⟨fun z => ⟨_,clips z⟩, clip.continuous.subtype_mk _, ?_, ?_, ?_⟩
    · exact fun z => Subtype.ext (ContinuousMap.ext fun r =>
        congrArg z.val (by simp))
    · rintro ⟨_,⟨k,s⟩,rfl⟩
      refine Subtype.ext (ContinuousMap.ext fun r => ?_)
      change path (k,s) (unitInterval.symm 1 * r) = x
      rw [path_apply]
      simp
    · intro; rfl
  · intro v
    change inclusion hnu (path (inclusion interior_subset v,1) 1) = _
    rw [path_apply,one_mul]
    simp

private lemma bijective_any
    (h : L.Stiff (SFT.anOver S) p)
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (g : C(T,Y)) (a : T) (ha : Collapses a)
    (t : T) (z : S.pt ℂ) (e : p (g t) = z) :
    Function.Bijective (L.evB R n (p.comp g) t e) := by
  subst z
  have := ha.contractibleSpace
  let q := PathConnectedSpace.somePath a t
  rw [show ⇑(L.evB R n (p.comp g) t (show _ = p (g t) from rfl)) =
    (h.tr R n (.mk (q.map g.continuous))) ∘ L.evB R n (p.comp g) a rfl from
      (funext <| h.tr_map_ev R n g (.mk q)).symm]
  exact (h.tr ..).bijective.comp (h.bijective R n g a ha rfl)

public lemma charts_of_stiff
    [T2Space Y] [LocallyCompactSpace Y] [StronglyLocallyContractibleSpace Y]
    (h : L.Stiff (SFT.anOver S) p) :
    Charts L p R n := by
  intro y U o hy
  obtain ⟨V,i,o',hy',T,_,_,_,f,g,a,ha,e⟩ := factor_cone y U (o.mem_nhds hy)
  -- Extend first to the cone T
  let j : C(T,Y) := ⟨fun z => g z,g.continuous.subtype_val⟩
  let ev (z) (hz : z ∈ V) : L.probeB (p.comp j) R n ≃ₗ[R] L.HB (p z) R n :=
    .ofBijective _ <| bijective_any L p R n h j a ha (f ⟨z,hz⟩) _
      (congrArg (p.restrict U) (e _))
  let rf := L.resB R n (p.restrict V) (p.comp j) f
    (fun z => congrArg (p.restrict U) (e z))
  let extend := rf.comp (ev y hy').symm.toLinearMap
  have val z hz m :
      value L p R n V z hz (extend m) = ev z hz ((ev y hy').symm m) :=
    L.evB_resB ..
  refine ⟨V,hy',i,extend,o',fun z hz => ?_,fun m => ?_,fun b => ?_⟩
  · rw [show _ ∘ extend = ev z hz ∘ (ev y hy').symm from funext (val z hz)]
    exact (ev z hz).bijective.comp (ev y hy').symm.bijective
  · rw [val,LinearEquiv.apply_symm_apply]
  · let rg := L.resB R n (p.comp j) (p.restrict U) g (fun _ => rfl)
    have eq : ev y hy' (rg b) = value L p R n U y hy b :=
      (L.evB_resB ..).trans (DFunLike.congr_fun (L.evS_congr _ _ _ _ _ _ (e _)) b)
    change rf ((ev y hy').symm _) = _
    rw [← eq, LinearEquiv.symm_apply_apply]
    exact (L.resB_trans ..).trans (DFunLike.congr_fun (L.resB_congr _ _ _ _ _ _ _ _ e) b)
end
end OAI.NumberTheory.Transcendence.PeriodRelations.UniformMeasurement.Calibration
