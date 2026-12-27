import JSP1045.PrymNodePlane

/-! An actual family of ordered pairs in a plane of sections. No
continuity of chosen roots is assumed. The node immersion and the
Cartesian ambient curve supply the required topology. -/
noncomputable section
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence Betti Analytic
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {S R : Scheme.{0}} {U D : SFT S} {Y : SFT R} {f : S ⟶ R}
    {T A : Type} [TopologicalSpace T] [TopologicalSpace A] [Plots A]
    {s : C(T,S.pt ℂ)} {x : T} {b : Cart f U Y} {u : D ⟶ U} {a : Plane A}

structure Slice (b : Cart f U Y) (u : D ⟶ U) (s : C(T,S.pt ℂ))
    (x : T) (a : Plane A) where
  chart : C(A,Y.pt (f.pt (s x)))
  onto : PathsOnto (chart.prodMap chart)
  param : C(a.allowed,T)
  center : param ⟨0,a.base⟩ = x
  vert (p) : f.pt (s (param p)) = f.pt (s x)
  index : D.pt (s x) → A
  at_node (i) : (chart (index i)).val = b.hom.pt (u.hom.pt i.val)
  zero (i) : a.w (index i) = 0
  sep (i j) : i ≠ j → a.det (index i,index j) ≠ 0
  roots (p : a.allowed) (y : A) : a.eqn y p.val = 0 →
    ∃ d : D.pt (s (param p)), b.hom.pt (u.hom.pt d.val) = (chart y).val

namespace Slice
variable (r : Slice b u s x a) [IsPreimmersion u.hom]

private lemma lift_point (v : C(a.domain,A)) (h : ∀ z, a.eqn (v z) (a.coeff z).val = 0) :
    ∃ l : C(a.domain,D.X.pt ℂ), (∀ z, D.π.pt (l z) = s (r.param (a.coeff z))) ∧
      ∀ z, b.hom.pt (u.hom.pt (l z)) = (r.chart (v z)).val := by
  choose d hd using fun z => r.roots (a.coeff z) (v z) (h z)
  have base (z) : D.π.pt (d z).val = s (r.param (a.coeff z)) := (d z).property
  refine ⟨⟨fun z => (d z).val,?_⟩,base,hd⟩
  apply u.hom.isEmbedding_pt.continuous_iff.mpr
  apply b.pb.isEmbedding_pt.continuous_iff.mpr
  have eq (z) : U.π.pt (u.hom.pt (d z).val) = s (r.param (a.coeff z)) := by
    rw [← Scheme.pt.pt_comp,u.over,base]
  refine ((continuous_subtype_val.comp (r.chart.continuous.comp v.continuous)).prodMk
    (s.continuous.comp (r.param.continuous.comp a.coeff.continuous))).congr ?_
  exact fun z => Prod.ext (hd z).symm (eq z).symm

private lemma unique {d : D.X.pt ℂ} {i : D.pt (s x)} (e : D.π.pt d = s x)
    (p : b.hom.pt (u.hom.pt d) = (r.chart (r.index i)).val) : d = i.val := by
  apply u.hom.isEmbedding_pt.injective
  apply b.pb.isEmbedding_pt.injective
  apply Prod.ext (p.trans (r.at_node i))
  change U.π.pt (u.hom.pt d) = U.π.pt (u.hom.pt i.val)
  rw [← Scheme.pt.pt_comp,u.over,← Scheme.pt.pt_comp,u.over,e]
  exact i.property.symm

set_option maxHeartbeats 500000 in
lemma incidence :
    ∃ I : Incidence a.domain D f s x,
      I.points b u = (r.chart.prodMap r.chart).comp a.incl := by
  obtain ⟨l,hl,pl⟩ := r.lift_point (ContinuousMap.fst.comp a.incl)
    (fun z => (a.solves z.val.val z.val.property).1)
  obtain ⟨k,hk,pk⟩ := r.lift_point (ContinuousMap.snd.comp a.incl)
    (fun z => (a.solves z.val.val z.val.property).2)
  have usePair (i j : D.pt (s x)) (ne : i ≠ j) :
      ∃ z : a.domain, r.param (a.coeff z) = x ∧ l z = i.val ∧ k z = j.val := by
    let z := a.label (r.index i) (r.index j) (r.zero i) (r.zero j) (r.sep i j ne)
    have e : r.param (a.coeff z) = x :=
      (congrArg r.param (Subtype.ext (a.at_root _ _ (r.zero i) (r.zero j)))).trans r.center
    exact ⟨z,e,r.unique ((hl z).trans (congrArg s e)) (pl z),
      r.unique ((hk z).trans (congrArg s e)) (pk z)⟩
  exact ⟨⟨r.param.comp a.coeff,l,k,fun z => r.vert _,hl,hk,usePair⟩,
    ContinuousMap.ext fun z => Prod.ext (Subtype.ext (pl z)) (Subtype.ext (pk z))⟩

include r in
theorem sweeps [CManifold A] [PathConnectedSpace A]
    [PathConnectedSpace (Y.pt (f.pt (s x)))] [Nontrivial (D.pt (s x))] :
    Sweeps b u s x := by
  obtain ⟨I,e⟩ := r.incidence
  obtain ⟨i,j,h⟩ := exists_pair_ne (D.pt (s x))
  apply I.from_open b u
  rw [e]
  exact r.onto.comp (a.paths (a.label _ _ (r.zero i) (r.zero j) (r.sep i j h)))

end Slice
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Slice.sweeps
