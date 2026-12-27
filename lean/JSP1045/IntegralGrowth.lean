import JSP1045.PathGrowth
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep

/-! A criterion for one-sided period growth using finitely many integrals
of algebraic forms along paths. The coefficients of the integrals live
on the marking cover. Local constancy suffices for uniform control. -/
noncomputable section
namespace JSP1045.PanelGrowth
open _root_.Topology Filter Set Matrix
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open OAI.AlgebraicGeometry.ZilberPink.PurePeriod
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

private theorem locally_finite {T : Type} [SACoord T] [TopologicalSpace T] [SASpace univ T]
    {g : T → ℂ} (hg : IsLocallyConstant g) : (range g).Finite := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  obtain ⟨n,V,h⟩ := SATopology.exists_good_cover univ T
  classical
  let z (i : Fin n) := if w : (V i).Nonempty then g w.choose else 0
  refine (Set.finite_range z).subset ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨i,hi⟩ := h.cover x
  have w : (V i).Nonempty := ⟨x,hi⟩
  have := (h.contractible i w).space
  have pc : IsPreconnected (V i) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  exact ⟨i,(dif_pos w).trans (hg.apply_eq_of_isPreconnected pc w.choose_spec hi)⟩

variable {H : Hall} {A : Type} [SACoord A] [TopologicalSpace A] [SASpace univ A]
  {S : Type} [SACoord S] [TopologicalSpace S] [SASpace univ S]

def markedSet (p : Paths H.Pt A) := {z : H.Mark × A | p.ok (H.loc z.1,z.2)}

theorem coefficient_bound {p : Paths H.Pt A} {w : H.Mark × A → ℂ}
    (hw : IsLocallyConstant (fun z : markedSet p => w z.val))
    {x : S → H.Mark} (cx : Continuous x) (sa : SemialgebraicMark x)
    {a : S → A} (ha : ∀ y, p.ok (H.loc (x y),a y)) (b : Growth S) :
    b.Bound (fun y => w (x y,a y)) := by
  let U : Set (S × A) := {z | p.ok (H.loc (x z.1),z.2)}
  have hU : SA univ (fun z => z ∈ U) :=
    p.sa.comp (((air_iff.mpr sa : SA univ (H.loc ∘ x)).comp SA.self.fst).prod_mk SA.self.snd)
  have := SASpace.subtype hU
  let t : U → markedSet p := fun z => ⟨(x z.val.1,z.val.2),z.prop⟩
  have ct : Continuous t := ((cx.comp continuous_subtype_val.fst).prodMk
    continuous_subtype_val.snd).subtype_mk _
  obtain ⟨c,hc⟩ := ((locally_finite (hw.comp_continuous ct)).image norm).bddAbove
  exact Growth.bounded (c := c) fun y => hc ⟨_,⟨⟨(y,a y),ha y⟩,rfl⟩,rfl⟩

/-- Each term is the integral of a pulled-back one-form coefficient times
a coordinate velocity. An endpoint evaluation can be a straight segment.
The coordinates and the paths depend on the unmarked point. -/
structure Integrals (H : Hall) (A : Type) [SACoord A] [TopologicalSpace A]
    (m : ℕ) (f : H.Mark → ℂ) where
  paths : Paths H.Pt A
  value : Fin m → H.Pt × A → ℂ
  factor : Fin m → H.Mark × A → ℂ
  flat (i) : IsLocallyConstant (fun z : markedSet paths => factor i z.val)
  integral (i) (z : H.Pt × A) : paths.ok z →
    ∃ F g v : ℝ → ℂ, value i z = F 1 - F 0 ∧
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt F (g t * v t) (Icc (0:ℝ) 1) t) ∧
      (∀ t : I, ‖g t‖ ≤ paths.size (z,t) ∧ ‖v t‖ ≤ paths.size (z,t))
  computes (s a) : paths.ok (H.loc s,a) →
    f s = ∑ i, factor i (s,a) * value i (H.loc s,a)

theorem Integrals.bound {m : ℕ} {f : H.Mark → ℂ} (p : Integrals H A m f)
    {x : S → H.Mark} (cx : Continuous x) (sa : SemialgebraicMark x)
    {b : Growth S} (hb : b.marks x) : b.Bound (f ∘ x) := by
  obtain ⟨a,K,hK,h⟩ := p.paths.chooseBound sa hb
  have hv (i : Fin m) : b.Bound (fun y => p.value i (H.loc (x y),a y)) := by
    apply Growth.bound_iff_soft.mpr
    apply (hK.soft.pow 2).of_le
    refine .of_forall fun y => Segment.bound ?_
    obtain ⟨F,g,v,e,hf,hg⟩ := p.integral i _ (h y).1
    refine ⟨F,g,v,e,hf,fun t ht => ?_⟩
    let u : I := ⟨t,ht.1,ht.2.le⟩
    exact ⟨(hg u).1.trans (h y |>.2 u).le,(hg u).2.trans (h y |>.2 u).le⟩
  have hw (i : Fin m) := coefficient_bound (p.flat i) cx sa (a := a) (fun y => (h y).1) b
  exact (Growth.sum (s := Finset.univ) (fun i _ => (hw i).mul (hv i))).congr
    (fun y => (p.computes (x y) (a y) (h y).1).symm)

variable {n : Type} [Fintype n] [DecidableEq n] {P : H.Mark → GL n ℂ}

theorem upper_integrals (h : ∀ i j, ∃ (A : Type) (_ : SACoord A) (_ : TopologicalSpace A)
    (_ : SASpace univ A) (m : ℕ), Nonempty (Integrals H A m (fun s => (P s).val i j))) :
    Upper P := by
  intro S _ _ _ x cx sa b hb i j
  obtain ⟨A,a,t,u,m,⟨p⟩⟩ := h i j
  exact p.bound cx sa hb

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.upper_integrals
