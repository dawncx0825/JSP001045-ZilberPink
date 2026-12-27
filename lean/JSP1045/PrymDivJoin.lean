/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors), commit
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/Transcendence/MumfordTate/M/FamCultivation.lean.
Here the affine parameters are redundant and we keep the critical
values along the path, so as to split off a direction afterwards.
-/
import JSP1045.PrymDivGood
import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
import OAI.NumberTheory.Transcendence.Geo.An.SFT

noncomputable section
set_option maxHeartbeats 95000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme Set Filter SFT
open OAI.NumberTheory.Transcendence Analytic

variable {ι : Type} [Fintype ι] {X : SchFT ℂ}

lemma joined_open [Connectivity] [Smooth X.π] [PreirreducibleSpace X.X]
    (U : X.X.Opens) (x y : X.ratPt) (hx : x.val.support ∈ U) (hy : y.val.support ∈ U) :
    JoinedIn {z : X.ratPt | z.val.support ∈ U} x y := by
  let Y := X.openSub U
  let i : Y ⟶ X := X.openImm U
  obtain ⟨a,rfl⟩ := (i.mem_range_analytic_pt x).mpr ⟨⟨_,hx⟩,rfl⟩
  obtain ⟨b,rfl⟩ := (i.mem_range_analytic_pt y).mpr ⟨⟨_,hy⟩,rfl⟩
  have : Smooth Y.π := by rw [← i.over]; infer_instance
  have : PreirreducibleSpace Y.X := i.hom.isOpenEmbedding.preirreducibleSpace
  have := (Connectivity.preconn_iff Y (Sp.pt (.id ℂ))).mpr inferInstance
  have : ConnectedSpace Y.ratPt := ⟨⟨a⟩⟩
  have := CManifold.lpc Y.ratPt
  have : PathConnectedSpace Y.ratPt := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨γ⟩ := PathConnectedSpace.joined a b
  refine ⟨γ.map (i.continuous_pt _), fun t => ?_⟩
  exact (γ t).val.support.property

lemma joined_critical [Connectivity] [Smooth X.π] [PreirreducibleSpace X.X]
    (P : Perturbation ι X) (hr : X.Renders P.h)
    {u : ι → ℂ} (d : MvPolynomial ι ℂ) (hd : MvPolynomial.eval u d ≠ 0)
    (x y : X.ratPt) (hx : X.π.Critical x.val (P.fiber u))
    (hy : X.π.Critical y.val (P.fiber u)) :
    JoinedIn {w : (ι → ℂ) × ℂ | MvPolynomial.eval w.1 d ≠ 0 ∧
      ∃ z : X.ratPt, X.π.Critical z.val (P.fiber w.1) ∧ w.2 = z.val.eval (P.fiber w.1)}
      (u,x.val.eval (P.fiber u)) (u,y.val.eval (P.fiber u)) := by
  let s := Params.mkPt (Sp.pt (RingHom.id ℂ)) u
  have es : Params.coord s = u := Params.coord_mkPt _ _
  obtain ⟨M⟩ := P.exists_model
  have := M.smooth hr
  have := M.preirreducibleSpace hr
  let V : (Params ι ℂ).X.Opens := PrimeSpectrum.basicOpen d
  let U := M.f.hom ⁻¹ᵁ V
  have mem (a : M.C.ratPt) : a.val.support ∈ U ↔ MvPolynomial.eval (Params.coord (M.f.pt a)) d ≠ 0 := by
    rw [← Params.mem_basicOpen]
    exact Iff.rfl
  let t (a : M.C.ratPt) := (Params.coord (M.f.pt a), a.val.eval M.val)
  have cont : Continuous t := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) ?_
    · exact (Sp.continuous_toRingHom_apply _ _).comp
        (continuous_subtype_val.comp (M.f.continuous_pt _))
    · exact continuous_iff_continuousAt.mpr fun a =>
        (pt.continuousAt_eval (x := a.val) (M.reg_val _ trivial)).comp continuousAt_subtype_val
  have lift (z : X.ratPt) (hz : X.π.Critical z.val (P.fiber u)) :
      ∃ a : M.C.ratPt, a.val.support ∈ U ∧ t a = (u,z.val.eval (P.fiber u)) := by
    obtain ⟨a,ha,hf⟩ := M.exists_pt z s (by rwa [es])
    refine ⟨a,?_,?_⟩
    · rwa [mem,hf,es]
    · unfold t
      rw [M.eval_val,ha,hf,es]
  obtain ⟨a,ha,ea⟩ := lift x hx
  obtain ⟨b,hb,eb⟩ := lift y hy
  rw [← ea,← eb]
  apply ((joined_open U a b ha hb).map cont.continuousOn).mono
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨(mem z).mp hz,M.p.pt z,M.critical z,M.eval_val z⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.joined_critical
