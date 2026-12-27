import JSP1045.PrymDivLocus
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Paths
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt

/-! Every loop in a smooth parameter space can be moved off the
complement of the interior chart. This also applies to slices fixing
the other parameters. -/
noncomputable section
set_option maxHeartbeats 95000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink.AG

lemma move_loop {T V A : Type} [Var T] [Var V] [Var A] [Smooth (model A).π]
    {f : T → V} (hf : OpenImm f) {g : A → V} (hg : Morph g)
    {x : T} {a : A} (he : g a = f x) (p : Path a a) :
    ∃ (q : Path x x) (r : Path a a), r.Homotopic p ∧ ∀ t, f (q t) = g (r t) := by
  let U := g ⁻¹' range f
  have ho : ZO U := hf.zo_range.preimage hg
  have : Fact (ZLC U) := ⟨ho.zlc⟩
  let y : U := ⟨a,x,he.symm⟩
  obtain ⟨⟨γ⟩,hγ⟩ := ho.openImm_val.paths_surjective y y (.mk p)
  let e := hf.isOpenEmbedding.isEmbedding.toHomeomorph
  let b : U → range f := fun z => ⟨g z.val,z.property⟩
  have cb : Continuous b := (hg.continuous.comp continuous_subtype_val).subtype_mk _
  have ey : e.symm (b y) = x := e.injective ((e.apply_symm_apply _).trans (Subtype.ext he))
  let q := (γ.map (e.symm.continuous.comp cb)).cast ey.symm ey.symm
  refine ⟨q,γ.map continuous_subtype_val,Path.Homotopic.Quotient.eq.mp hγ,?_⟩
  exact fun t => congrArg Subtype.val (e.apply_symm_apply (b (γ t)))

namespace BranchSystem

variable {X : SchFT ℂ} {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)

lemma zo_good [Smooth X.π] [IsProper X.π] : ZO W.good := by
  obtain ⟨U,hU⟩ := W.good_is_algebraic
  let I := {q : MvPolynomial W.ι ℂ // PrimeSpectrum.basicOpen q ≤ U}
  let A := fun i : I => nz (fun u => MvPolynomial.eval u i.val)
  have eq : W.good = ⋃ i, A i := by
    ext u
    let z := SFT.Params.mkPt (Sp.pt (RingHom.id ℂ)) u
    have e : SFT.Params.coord z = u := SFT.Params.coord_mkPt _ _
    have h : u ∈ W.good ↔ z.val.support ∈ U := by rw [← hU,e]
    rw [h,mem_iUnion]
    constructor
    · intro hz
      obtain ⟨_,⟨q,rfl⟩,hq,sub⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz U.isOpen
      refine ⟨⟨q,sub⟩,?_⟩
      change MvPolynomial.eval u q ≠ 0
      simpa only [e] using (SFT.Params.mem_basicOpen z q).mp hq
    · rintro ⟨i,hi⟩
      apply i.property
      apply (SFT.Params.mem_basicOpen z i.val).mpr
      rw [e]
      exact hi
  rw [eq]
  exact zo_iUnion fun i => (Morph.mvPolynomial_eval (f := id) morph_apply i.val).zo_nz

end BranchSystem
end JSP1045.Prym
#print axioms JSP1045.Prym.move_loop
#print axioms JSP1045.Prym.BranchSystem.zo_good
