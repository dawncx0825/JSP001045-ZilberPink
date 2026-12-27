import JSP1045.PrymNearScope

/-! On a basic radial section the inertia route is exactly the
positive Betti circle, with basepoint the endpoint of the marked ray. -/
noncomputable section
set_option maxHeartbeats 630000
namespace JSP1045.Prym.MarkedSmoothing.Scope
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology Metric
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open Near WholeCover Bank MumfordTate.M Milnor
open scoped unitInterval

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C} {E : Z.Split}
    {o : Hom D Z.C.Y.H} {f : C(D.Pt,(Sp Z.B.A).pt ℂ)} {x : D.Pt}
    (A : Z.Scope F E o f x) {zero : o.ψ Z.C.t = 0}

private lemma finish_turn [Current] {J U : Hall} {e : Edge J.A U.A} {x : J.Pt}
    {u : U.Pt} {a : Tangent.Ray e.A}
    (r : e.Runs a x.toRingHom u.toRingHom) (q : Path u u)
    (d : I → Tangent.Ray e.A) (d0 : d 0 = a) (d1 : d 1 = a.turn 1)
    (fam : e.Family d)
    (start : ∀ i, (d i).point 0 = x.toRingHom.comp e.base)
    (finish : ∀ i, (d i).point 1 = (q i).toRingHom.comp e.loc)
    (exp : ∀ i j, (d i).point j e.t ≠ 0 → Puiseux.q ((d i).z j) = (d i).point j e.t) :
    e.inertia r = U.sail (.mk q) := by
  change e.up r (r.turn 1) (.refl _) = _
  refine (congrArg (fun p => e.up r (r.turn 1) p) (J.sail_refl (x := x)).symm).trans ?_
  refine e.up_hall_sail r (r.turn 1) (Path.refl x) q d d0 d1 ?_ fam
  intro i
  have ct : Continuous (fun j : I => (i,j)) := continuous_const.prodMk continuous_id
  exact ⟨start i,finish i,fam.cont.comp ct,
    fam.arg.comp ct.continuousOn fun _ h => h,exp i⟩

private lemma turn_q (s : ℝ) (i : I) :
    spin s i = (s:ℂ) * Puiseux.q (i:ℝ) := by
  rw [spin,mul_comm]
  simp only [phase,ContinuousMap.coe_mk,sq,← Complex.exp_add,Puiseux.q]
  congr 2
  ring

private def point (t : ℂ) : Z.C.Y.Pt :=
  let h : Based A.axis.y := ⟨fun r => by
    rw [A.center]
    change (Sp.pt (o.pt x).toRingHom).toRingHom _ = _
    rw [Sp.toRingHom_pt]
    exact (o.pt x).commutes r⟩
  h.point (A.axis.a.j t)

private lemma point_cont : Continuous A.point := by
  refine Sol.isEmbedding.continuous_iff.mpr (continuous_pi fun r => ?_)
  have c : Continuous (fun x : (Sp Z.C.Y.A).pt ℂ => x.eval (Sp.raw r)) :=
    continuous_iff_continuousAt.mpr fun _ => pt.continuousAt_eval (Sp.regAt_raw _ _)
  exact (c.comp (continuous_subtype_val.comp A.axis.a.j.continuous)).congr fun _ => Sp.eval_raw _ _

theorem spin_path [Current] :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a : AtRay Z.C o zero x, A.RunsAt ε a →
      ∃ q : Path (Z.finish a) (Z.finish a),
        a.inertia = Z.C.star.U.H.sail (.mk q) ∧
        ∀ i, (Sp.map Z.C.star.loc.ψ).pt (Z.C.star.U.H.seat (q i)) =
          (A.axis.a.j (spin ε i)).val := by
  obtain ⟨r,pos,h⟩ := Metric.eventually_nhds_iff.mp A.axis.a.right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos)] with ε ep es
  intro a ha
  let e := baseEdge Z.C o zero
  let v (ij : I × I) := A.point (spin ((ij.2:ℝ)*ε) ij.1)
  have cv : Continuous v := A.point_cont.comp (by fun_prop)
  have begin_eq (j : I) : (v (0,j)).toRingHom = a.ray.point j := by
    rw [ha.1]
    unfold v
    rw [spin_zero]
    rfl
  have end_eq (j : I) : (v (1,j)).toRingHom = a.ray.point j := by
    rw [ha.1]
    unfold v
    rw [spin_one]
    rfl
  have time (i j : I) : v (i,j) Z.C.t = spin ((j:ℝ)*ε) i := by
    refine (Sp.eval_raw (A.axis.a.j (spin ((j:ℝ)*ε) i)).val Z.C.t).symm.trans (h ?_)
    rw [dist_zero_right,spin,norm_mul,norm_pow,norm_phase,one_pow,one_mul]
    exact lt_of_le_of_lt (norm_rayTime ep j) es
  have prof (i j : I) : v (i,j) Z.C.t = a.ray.point j e.t * Puiseux.q (i:ℝ) := by
    rw [← begin_eq]
    change v (i,j) Z.C.t = v (0,j) Z.C.t * _
    rw [time,time,spin_zero,turn_q]
  have start (i : I) : (v (i,0)).toRingHom = x.toRingHom.comp e.base := by
    rw [← show a.ray.point 0 = x.toRingHom.comp e.base from a.runs.start,← begin_eq]
    simp [v,spin]
  have hit (i : I) : v (i,1) ∈ range Z.C.star.loc.pt := by
    rw [Z.C.star.range_pt,Set.mem_ofPred_eq,time]
    simp [spin,show ε ≠ 0 from ne_of_gt ep,show phase i ≠ 0 by simp [phase]]
  choose l hl using hit
  have cl : Continuous l := Z.C.star.openImm.isOpenEmbedding.isEmbedding.continuous_iff.mpr
    ((cv.comp (continuous_id.prodMk continuous_const)).congr fun i => (hl i).symm)
  have loc : a.ray.point 1 = (Z.C.star.loc.pt (Z.finish a)).toRingHom := a.runs.finish
  let q : Path (Z.finish a) (Z.finish a) := ⟨⟨l,cl⟩,
    Z.C.star.inj ((hl 0).trans (Sol.ext (RingHom.congr_fun ((begin_eq 1).trans loc)))),
    Z.C.star.inj ((hl 1).trans (Sol.ext (RingHom.congr_fun ((end_eq 1).trans loc))))⟩
  refine ⟨q,?_,fun i => ?_⟩
  · let d (i : I) : Tangent.Ray e.A :=
      ⟨fun j => (v (i,j)).toRingHom,fun j => a.ray.z j + (i:ℝ)⟩
    have d0 : d 0 = a.ray := Ray.ext (funext begin_eq) (by funext j; simp [d])
    have d1 : d 1 = a.ray.turn 1 :=
      Ray.ext (funext end_eq) (by funext j; simp [d,Ray.turn])
    have orig {i j : I} (ne : (d i).point j e.t ≠ 0) : a.ray.point j e.t ≠ 0 := by
      change v (i,j) Z.C.t ≠ 0 at ne
      rw [prof] at ne
      exact left_ne_zero_of_mul ne
    have fam : e.Family d :=
      ⟨(forget Z.C.Y.H).continuous.comp cv,
        (a.runs.arg.comp continuous_snd.continuousOn (fun _ h => orig h)).add
          (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).continuousOn⟩
    refine finish_turn (J := D) (U := Z.C.star.U.H) (x := x) a.runs q d d0 d1 fam start
      (fun i => congrArg Sol.toRingHom (hl i).symm) ?_
    intro i j ne
    change Puiseux.q (a.ray.z j + (i:ℝ)) = v (i,j) Z.C.t
    rw [Puiseux.q_add,a.runs.exp j (orig ne),prof]
  · apply (Z.C.star.loc.seatOfEq (hl i)).trans
    unfold v
    rw [show ((1:I):ℝ)*ε = ε by simp]
    exact Sp.pt_toRingHom _

end JSP1045.Prym.MarkedSmoothing.Scope
#print axioms JSP1045.Prym.MarkedSmoothing.Scope.spin_path
