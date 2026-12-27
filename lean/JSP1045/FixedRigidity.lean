import JSP1045.QuotientLeaf
import JSP1045.DirectInitialGroup
import JSP1045.MarkSector
import OAI.AlgebraicGeometry.ZilberPink.Period.RankConst

/-! A fixed semiabelian chart satisfies the geometric test of the
arithmetic descent if its marked variation is a quotient in a common frame. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

variable {q : Question}

theorem generic_flag_rank (good : q.X.Good) {x : q.Space} {σ : Root q.a}
    (ha : InArea q.X q.π q.j σ x) {N : Subgroup (GL q.X.n ℂ)}
    (sub : q.G σ x ≤ N) (rat : DefinedOver ℚ (SetLike.coe N))
    {y : q.Space} (hy : y ∈ q.Zq σ x) :
    orbitRank (tangent N) (q.X.V.fiber (q.mark y)).F =
      orbitRank (tangent N) (q.X.V.fiber (q.mark x)).F := by
  let A := q.Zq σ x
  have : ConnectedSpace A := isConnected_iff_connectedSpace.mp ha.connected
  have cont : Continuous (A.domRestrict q.mark) := by
    have mp : Morph (fun z : q.Space => z ∘ q.π) := Morph.pi fun _ => Morph.id.apply _
    exact ((good.continuousOn q.j).comp mp.continuous.continuousOn
        (show MapsTo (fun z : q.Space => z ∘ q.π) A _ from fun _ => area_sector)).domRestrict
  exact good.orbitRank_const cont (fun z => (le_sym z.prop).trans sub) rat
    ⟨y,hy⟩ ⟨_,ha.self⟩

variable {G : AGp (Sp ℂ)} (d : G.SemiData)
variable {V : Set q.Space} [Fact (ZLC V)] {j : q.Space → Points d}
variable {W Y : Set (Points d)}

theorem fixed_rigidity (good : q.X.Good)
    (hj : Imm (V.domRestrict j)) (sm : Smooth (model V).π)
    (cw : ZC q.Z) (wv : q.Z ⊆ V) (dw : zcl (j '' q.Z) = W)
    (yv : q.Y ⊆ V) (jy : MapsTo j q.Y Y)
    (cy : ZC Y) (maxi : Maximal (Atypical (torsionCoset d) Y) W)
    (u : q.X.H.Mark → LieG G)
    (hu : ContinuousOn u (q.X.H.loc ⁻¹' (q.X.coords ⁻¹' (q.T.fst '' V))))
    (proj : ∀ z ∈ V ∩ q.sector, expG d (u (q.mark z)) = j z)
    (A : Matrix (Option (BettiFrame.Index G)) q.X.n ℂ)
    (surj : Function.Surjective A.mulVecLin)
    (compat : ∀ z ∈ V ∩ q.sector, (q.X.V.fiber (q.mark z)).IsHom
      ((BettiFrame.data d).homology.markedMHS (u (q.mark z))) A) :
    q.Rigid := by
  intro ι _ U a f x σ N ho hc ha an fy sect center area eq lift sub rat hm gain
  obtain ⟨y,hy,gen⟩ := attains_sym good area
  have yz : y ∈ q.Z := eq.subset (area_hull hy)
  have ys : y ∈ V ∩ q.sector := ⟨wv yz,area_sector hy⟩
  have en := generic_flag_rank (q := q) good area sub rat hy
  have eg : mtRank (q.X.V.fiber (q.mark y)) =
      orbitRank (tangent (q.G σ x)) (q.X.V.fiber (q.mark x)).F := by
    change orbitRank (tangent (piece q.X q.π q.j y).mt) (piece q.X q.π q.j y).F = _
    rw [gen]
    exact generic_flag_rank (q := q) good area le_rfl (rational_sym good area) hy
  have cov : q.Z ⊆ zcl (f '' U) := by
    obtain ⟨g,hg,eg',inv⟩ := lift
    apply subset_zcl_of_germ (eq ▸ σ.zi_hull area.mem) cw.zk (eq.subset (σ.mem_hull area.mem))
    have ne := hg.continuousAt.preimage_mem_nhds (ho.mem_nhds (eg'.symm ▸ ha))
    filter_upwards [inv,mem_nhdsWithin_of_mem_nhds ne] with z hz h
    exact ⟨_,h,hz⟩
  have fv : MapsTo f U V := image_subset_iff.mp (fy.trans yv)
  have fp (s) (hs : s ∈ U) := proj _ ⟨fv hs,sect hs⟩
  let l := fun t => u (q.mark (f t))
  have al : ∀ t ∈ U, AnalyticAt ℂ l t := by
    intro t ht
    have ct : Continuous (q.T.fst (r := q.r) (J := q.J)) :=
      continuous_pi fun _ => continuous_apply _
    exact BettiFrame.sector_log_analytic d good q.j hj.morph ct hu (an t ht)
      ((ho.eventually_mem ht).mono fun _ h => fv h)
      ((ho.eventually_mem ht).mono fun _ h => sect h) ((ho.eventually_mem ht).mono fp)
  have hw : expG d (u (q.mark y)) ∈ W := by
    rw [proj y ys,← dw]
    exact subset_zcl (mem_image_of_mem j yz)
  rw [← en,← eg] at gain ⊢
  exact quotient_chart_of_rank d (M := fun t => q.X.V.fiber (q.mark (f t)))
    (u := l) (X := q.X.V.fiber (q.mark y)) hj cw wv dw ho hc ha al fv
    (fun _ h => jy (fy (mem_image_of_mem _ h))) fp cov hw surj (compat y ys)
    (fun _ h => compat _ ⟨fv h,sect h⟩) ((le_sym hy).trans sub) hm cy maxi
    (chart_log_rank d hj sm (al a ha) ((ho.eventually_mem ha).mono fun _ h => fv h)
      ((ho.eventually_mem ha).mono fp)) gain

end JSP1045
