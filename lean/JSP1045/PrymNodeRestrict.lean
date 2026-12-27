import JSP1045.PrymNodeRetained
import JSP1045.PrymNodePullGerm
import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots

/-! The coefficient of a retained differential is read on the
normalization. This includes its value at a retained zero of the branch
section, with no division by that section. -/
noncomputable section
set_option maxHeartbeats 280000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic
variable {K : Type} [Field K] {P : SNC K} {x : P.U.X}
    {s v a w : P.bar.X.Raw} {m : (omega P.bar).Raw} {l : (logOmega P).Raw}

def restrictForm (P : SNC K) (l : (logOmega P).Raw) : (omega P.U).Raw :=
  (LogFam.Map.allows P.logJ).omegaMap.rawMap l

lemma restrictForm_dx (r : P.bar.X.Os (P.j.hom x))
    (h : l (P.j.hom x) =
      r • (P.family.diff.stalk (P.j.hom x)).dx (s (P.j.hom x))) :
    restrictForm P l x =
      P.j.hom.mapOs x r • ((od P.U).stalk x).dx ((P.j.hom.rawMap s) x) := by
  let u := LogFam.Map.allows P.logJ x
  change u.omegaMap (l (P.j.hom x)) = _
  rw [h]
  erw [map_smulₛₗ u.omegaMap,u.omegaMap_dx]
  all_goals rfl

theorem restrictForm_coeff [DivisorFacts] (z : P.U.X.pt ℂ)
    (chart : P.bar.π.Chart (P.j.hom z.support) (fun _ : Unit => s (P.j.hom z.support)))
    (hm : InBasis P.bar v s m a (P.j.hom z.support))
    (eq : poleMap P (P.j.hom z.support) (m (P.j.hom z.support)) =
      w (P.j.hom z.support) • l (P.j.hom z.support)) :
    ∃ r : P.U.X.Raw,
      (P.j.hom.pt z).eval a = (P.j.hom.pt z).eval v * (P.j.hom.pt z).eval w * z.eval r ∧
      restrictForm P l z.support =
        r z.support • ((od P.U).stalk z.support).dx ((P.j.hom.rawMap s) z.support) := by
  obtain ⟨u,e,hu⟩ := hm.retained ⟨_,rfl⟩ chart eq
  obtain ⟨r,_,hr⟩ := P.bar.X.exists_regAt u
  refine ⟨P.j.hom.rawMap r,?_,?_⟩
  · rw [← pt.eval_pt,← map_mul,← map_mul,pt.eval_def,pt.eval_def _ (v*w*r)]
    apply congrArg
    change a (P.j.hom z.support) = v _ * w _ * r (P.j.hom z.support)
    rw [hr,e]
  · rw [restrictForm_dx (s := s) u hu]
    change _ = P.j.hom.mapOs z.support (r (P.j.hom z.support)) • _
    rw [hr]

local notation "D" => ℂ × ℂ

theorem lift_normalization {G : D → P.bar.X.pt ℂ} {b : (Sp K).pt ℂ}
    (hg : HolAt G 0) (h : ∀ᶠ z in 𝓝 0, P.bar.π.pt (G z) = b)
    (hx : (G 0).support ∈ Set.range P.j.hom) :
    ∃ g : D → P.U.X.pt ℂ, HolAt g 0 ∧ ∀ᶠ z in 𝓝 0,
      P.j.hom.pt (g z) = G z ∧ P.U.π.pt (g z) = b := by
  have hr := (pt.mem_range_pt_iff P.j.hom (G 0)).mpr hx
  obtain ⟨u,hu⟩ := hr
  let y : P.bar.π.An b := ⟨G 0,h.self_of_nhds⟩
  have hy : HolAt (returnTo (Y := P.bar) y ∘ G) 0 := by
    apply regAt_subtype.mpr
    exact hg.congr (h.mono fun _ hz => (returnTo_val (Y := P.bar) y hz).symm)
  have ub : P.U.π.pt u = b := by rw [← P.j.over,pt.pt_comp,hu,h.self_of_nhds]
  have mem : (returnTo (Y := P.bar) y ∘ G) 0 ∈ Set.range (P.j.pt (s := b)) :=
    ⟨⟨u,ub⟩,Subtype.ext (hu.trans (returnTo_val (Y := P.bar) y h.self_of_nhds).symm)⟩
  obtain ⟨f,hf,e⟩ := P.j.exists_regAt_lift hy mem
  refine ⟨fun z => (f z).val,regAt_subtype.mp hf,?_⟩
  filter_upwards [h,e] with z hz he
  exact ⟨(congrArg Subtype.val he).trans (returnTo_val (Y := P.bar) y hz),(f z).prop⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.restrictForm_coeff
#print axioms JSP1045.Prym.Graph.lift_normalization
