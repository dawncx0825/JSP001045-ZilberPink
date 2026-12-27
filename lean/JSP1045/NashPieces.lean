module
import all OAI.NumberTheory.Transcendence.Geo.SA.NashSimplex
public import OAI.NumberTheory.Transcendence.Geo.SA.NashScheme
public import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
public import OAI.NumberTheory.Transcendence.Curves.PathTopology
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelPath
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
import OAI.NumberTheory.Transcendence.Eff.QE

/-
SPDX-License-Identifier: Apache-2.0
The local chart argument adapts OpenAI/math (OpenAI and contributors),
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/SA/NashSimplex.lean
-/

/-! Relative degree-one Betti classes are detected by piecewise
smooth semialgebraic paths, also when the marked points coincide. -/
@[expose] public noncomputable section
namespace JSP1045.PanelGrowth
open _root_.Topology Filter Set CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence Geo Analytic Betti Curves
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] [Plots X] [SACoord X]

inductive Pieces : ∀ {x y : X}, Path x y → Prop
  | single {x y : X} (p : Path x y) (f : ℝ → X) (sa : SA univ f)
      (smooth : SmoothOn f (Icc 0 1)) (agree : ∀ t : I, f t = p t) : Pieces p
  | join {x y z : X} {p : Path x y} {q : Path y z} (hp : Pieces p) (hq : Pieces q) :
      Pieces (p.trans q)

variable [SASpace univ X]

private lemma near [SATopology] {x : X} {n : ℕ} (e : Chart X (Cn n))
    (xe : x ∈ e.source) (pe : SA univ e) :
    ∃ V ∈ 𝓝 x, ∀ y z, ∀ p : Path y z, range p ⊆ V →
      ∃ q : Path y z, Path.Homotopic.Quotient.mk q = .mk p ∧ Pieces q := by
  obtain ⟨S,xs,se,so,ps,hc⟩ := SA.contractible_basis univ (e.open_source.mem_nhds xe)
  have := hc.space
  have sc : IsSimplyConnected S := by exact inferInstanceAs (SimplyConnectedSpace S)
  have : e '' S ∈ 𝓝 (e x) := by
    rw [← e.map_nhds_eq xe]
    exact image_mem_map (so.mem_nhds xs)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp this
  let B := Metric.ball (e x) r
  have xb : e x ∈ B := Metric.mem_ball_self hr
  obtain ⟨g,pg,gi⟩ := Betti.inverse_chart e pe ps se (hb xb) SA.const_univ
  have ghol : HolOn g B := by
    refine RegOn.congr (e.symm.regOn.mono ?_) Metric.isOpen_ball (gi.symm.mono hb)
    apply hb.trans
    rintro _ ⟨_,hy,rfl⟩
    exact e.map_source (se hy)
  have ge : LeftInvOn g e S := fun _ hy =>
    (gi (mem_image_of_mem _ hy)).trans (e.left_inv (se hy))
  let V := S ∩ e ⁻¹' B
  have vo : IsOpen V := (e.regOn.mono se).continuousOn.isOpen_inter_preimage so Metric.isOpen_ball
  refine ⟨V,vo.mem_nhds ⟨xs,xb⟩,fun y z p hp => ?_⟩
  have hy := hp p.source_mem_range
  have hz := hp p.target_mem_range
  let l := fun t : ℝ => (1-Complex.ofRealCLM t) • e y + Complex.ofRealCLM t • e z
  have lt (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : l t ∈ B := by
    change (1-(t:ℂ)) • e y + (t:ℂ) • e z ∈ B
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.coe_smul, Complex.coe_smul]
    exact convex_ball _ _ hy.2 hz.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)
  have sm : SmoothOn (g ∘ l) (Icc 0 1) := fun t ht =>
    (ghol (lt t ht)).smoothAt.comp (smoothAt_of_contDiff (by unfold l; fun_prop))
  let q : Path y z := ⟨⟨fun t => g (l t), by
    exact continuous_iff_continuousAt.mpr (fun t => (sm t.prop).continuousAt.comp
      continuous_subtype_val.continuousAt)⟩,
    by simp [l,ge hy.1],by simp [l,ge hz.1]⟩
  refine ⟨q,path_class_eq sc ?_ (hp.trans inter_subset_left),
    .single q (g ∘ l) (pg.comp (show SA univ (fun t : ℝ => (1-(t:ℂ)) • e y + (t:ℂ) • e z) from by sadef)) sm (fun _ => rfl)⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨a,ha,eq⟩ := hb (lt t t.prop)
  change g (l t) ∈ S
  rw [← eq,ge ha]
  exact ha

lemma piecewise [SATopology]
    (chart : ∀ x : X, ∃ (n : ℕ) (e : Chart X (Cn n)), x ∈ e.source ∧ SA univ e)
    {x y : X} (p : Path x y) : ∃ q : Path x y, p.Homotopic q ∧ Pieces q := by
  have all := path_induction (fun (x y : X) a => ∃ q : Path x y,
      Path.Homotopic.Quotient.mk q = a ∧ Pieces q)
    (by
      rintro x y z _ _ ⟨p,rfl,hp⟩ ⟨q,rfl,hq⟩
      exact ⟨p.trans q,rfl,.join hp hq⟩)
    (fun x => by obtain ⟨n,e,h,g⟩ := chart x; exact near e h g)
  obtain ⟨q,e,hq⟩ := all _ _ (.mk p)
  exact ⟨q,Path.Homotopic.Quotient.eq.mp e.symm,hq⟩

variable {S : Scheme.{0}} {Y D : SFT S} {s : S.pt ℂ}

theorem fixed_detect (f : D ⟶ Y) [Smooth Y.π] [PathConnectedSpace (Y.pt s)]
    (x : D.pt s) (v : (Cell.pair f).HB s ℂ 1) (hv : v ≠ 0) :
    ∃ (y : D.pt s) (q : Path (f.an s x) (f.an s y)), Pieces q ∧
      relValue (f.an s) q (Cell.pairB s ℂ 1 f v) ≠ 0 := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  have : SASpace univ (Y.pt s) := SA.an_space Y.π SA.const_univ
  by_contra! hn
  apply hv
  apply (Cell.pairB s ℂ 1 f).injective
  rw [map_zero]
  apply relValue_ext_based (x := x) (f.an s)
  intro y p
  have chart : ∀ x : Y.pt s, ∃ (n : ℕ) (e : Chart (Y.pt s) (Cn n)),
      x ∈ e.source ∧ SA univ e :=
    fun _ => ⟨_,exists_nash_coord univ (Y.π.smoothAt _)⟩
  obtain ⟨q,hq,h⟩ := piecewise chart p
  rw [relValue_homotopic (f.an s) hq,map_zero]
  exact hn y q h

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.fixed_detect
