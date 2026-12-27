import JSP1045.PrymNodeMoving
import JSP1045.PrymUniformMatch
import JSP1045.PrymNearClip
import JSP1045.PrymRelayAxial
import JSP1045.PrymFlexibleRay



/-! Deform the frozen disk into the image of a second disk under
a time-preserving map. All parameters except time may drift. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym.Disk
open AlgebraicGeometry CategoryTheory Scheme Filter _root_.Topology Function Metric
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open scoped unitInterval
variable {S T : Hall} {b : CurveInduction S} [Fintype b.ι]
    {e : CurveInduction T} [Fintype e.ι]

lemma axis_reg {x : b.Y.Pt} (h : x b.t = 0) : HolAt (axis b x) 0 := by
  obtain ⟨D⟩ := coordinates b h (c := 1) (by simp)
  have hh : HolAt D.F (other b x,0) := D.hol _ (mem_ball_self D.pos) _ (mem_ball_self D.pos)
  exact (hh.comp (f := fun t : ℂ => (other b x,t)) (regAt_const.prodMk regAt_id)).congr
    ((axis_disk D h).mono fun _ e => e.symm)

lemma drift {y : b.Y.Pt} (h : y b.t = 0) {f : ℂ → b.Y.Pt} (u : f 0 = y)
    (v : HolAt f 0) (w : ∀ᶠ t in 𝓝 (0:ℂ), f t b.t = t) :
    ∃ q : ℂ × I → b.Y.Pt, (∀ i : I, q (0,i) = y) ∧
      (∀ i : I, ∀ᶠ z in 𝓝 ((0:ℂ),i), ContinuousAt q z) ∧
      (∀ i : I, ∀ᶠ z in 𝓝 ((0:ℂ),i), q z b.t = z.1) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), q (t,0) = axis b y t) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), q (t,1) = f t) := by
  obtain ⟨D⟩ := coordinates b h (c := 1) (by simp)
  let p (z : ℂ × I) := (other b y + ((z.2:ℝ):ℂ) • (other b (f z.1) - other b y), z.1)
  have hz (i : I) : p (0,i) = (other b y,0) := by simp [p,u]
  have cp (z : ℂ × I) (a : ContinuousAt f z.1) : ContinuousAt p z := by
    have c : ContinuousAt (fun z : ℂ × I => ((z.2:ℝ):ℂ)) z := by fun_prop
    exact (continuousAt_const.add (c.smul
      (((continuous_other b).continuousAt.comp (a.comp continuousAt_fst)).sub continuousAt_const))).prodMk
        continuousAt_fst
  have near (i : I) : ∀ᶠ z in 𝓝 ((0:ℂ),i),
      (p z).1 ∈ ball (other b y) D.δ ∧ (p z).2 ∈ ball 0 D.δ := by
    have a := (cp (0,i) v.continuousAt).tendsto
    rw [hz] at a
    exact a.eventually (prod_mem_nhds (ball_mem_nhds _ D.pos) (ball_mem_nhds _ D.pos))
  refine ⟨D.F ∘ p,fun i => ?_,fun i => ?_,fun i => ?_,?_,?_⟩
  · rw [comp_apply,hz,← h]
    exact D.left.self_of_nhds
  · have t : Tendsto Prod.fst (𝓝 ((0:ℂ),i)) (𝓝 (0:ℂ)) := continuousAt_fst
    filter_upwards [near i,t.eventually v.eventually] with z j l
    exact (D.hol _ j.1 _ j.2).continuousAt.comp (f := p) (cp z l.continuousAt)
  · exact (near i).mono fun z j => D.time _ j.1 _ j.2
  · filter_upwards [axis_disk D h] with t ht
    rw [ht]
    change D.F (other b y + ((0:ℝ):ℂ) • (other b (f t) - other b y),t) = _
    rw [Complex.ofReal_zero,zero_smul,add_zero];rfl
  · have t := v.continuousAt.tendsto
    rw [u] at t
    filter_upwards [t.eventually D.left,w] with z hz he
    rw [he] at hz
    simpa [p,add_comm] using hz

variable {α : Type} [Finite α] {C : FreeBase (hallChart S) α} [Fintype C.ι]
lemma vary (d : Hom e.Y.H C.Y.H) (hd : d.ψ C.t = e.t)
    (s : e.Y.Pt) (hs : s e.t = 0) :
    ∃ q : ℂ × I → C.Y.Pt,
      Near.Vary.Motion (Near.time C) (C.Y.H.seat ∘ q) (C.Y.H.seat (d.pt s)) ∧
      (∀ i : I, q (0,i) = d.pt s) ∧
      (∀ i : I, ∀ᶠ z in 𝓝 ((0:ℂ),i), ContinuousAt q z) ∧
      (∀ i : I, ∀ᶠ z in 𝓝 ((0:ℂ),i), q z C.t = z.1) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), q (t,0) = axis C.toCurveInduction (d.pt s) t) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), q (t,1) = d.pt (axis e s t)) := by
  have ht : d.pt s C.t = 0 := by change s (d.ψ _) = 0;rw [hd,hs]
  have u : HolAt (d.pt ∘ axis e s) 0 := by
    refine RegAt.comp ?_ (axis_reg hs)
    exact Sol.regAt_iff.mpr (.of_forall fun x a => Sol.regAt_apply x (d.ψ a))
  have v : ∀ᶠ t in 𝓝 (0:ℂ), d.pt (axis e s t) C.t = t := by
    have a : ∀ᶠ t in 𝓝 (0:ℂ), domain e s t :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (domain_near e s)
    filter_upwards [a] with t h
    change axis e s t (d.ψ _) = t
    rw [hd,axis_time e h hs]
  obtain ⟨q,z,c,t,l,r⟩ := drift (b := C.toCurveInduction) ht
    (show (d.pt ∘ axis e s) 0 = d.pt s by rw [comp_apply,axis_zero]) u v
  refine ⟨q,⟨fun i => congrArg C.Y.H.seat (z i),fun i =>
    (c i).mono fun _ h => C.Y.H.seat.continuous.continuousAt.comp h,fun i => ?_,?_⟩,z,c,t,l,r⟩
  · filter_upwards [t i] with w hw
    change (Sp.pt (q w).toRingHom).eval (Sp.raw C.t) = w.1
    rw [Sp.eval_raw,Sp.toRingHom_pt]
    exact hw
  · apply Sp.regAt_pt_iff.mpr
    have h : HolAt (fun t => q (t,1)) 0 := u.congr (r.mono fun _ e => e.symm)
    exact regAt_pi'.mpr (Sol.regAt_iff.mp h)

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.vary
end





/-! Horizontal paths of radial rays. At time zero the path is constant. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter _root_.Topology Metric Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open WholeCover Near Bank Disk
open scoped unitInterval
local notation "ρ" => algebraMap ℚ ℚ_[2]

lemma uniform_axis {P : ℂ × I → Prop} (h : ∀ i : I, ∀ᶠ z in 𝓝 ((0:ℂ),i), P z) :
    ∀ᶠ t in 𝓝 (0:ℂ), ∀ i : I, P (t,i) := by
  have m : ({0} : Set ℂ) ×ˢ (univ : Set I) ⊆ interior {z | P z} := by
    rintro ⟨z,i⟩ ⟨e,_⟩
    change z = 0 at e;subst z;exact mem_interior_iff_mem_nhds.mpr (h i)
  obtain ⟨u,v,ou,_,hu,hv,t⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    isOpen_interior m
  filter_upwards [ou.mem_nhds (hu rfl)] with z hz i
  exact interior_subset (t (show (z,i) ∈ u ×ˢ v from ⟨hz,hv (mem_univ _)⟩))

lemma uniform_short {P : I → Prop} (h : ∀ᶠ i in 𝓝 (0:I), P i) :
    ∀ᶠ i in 𝓝[>] (0:I), ∀ j, P (i*j) := by
  obtain ⟨r,hr,hp⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)] with i hi j
  refine hp (lt_of_le_of_lt ?_ (show dist i 0 < r from hi))
  change dist (i.val*j.val) (0:ℝ) ≤ dist i.val 0
  rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonneg (mul_nonneg i.prop.1 j.prop.1),
    abs_of_nonneg i.prop.1]
  exact mul_le_of_le_one_right i.prop.1 j.prop.2

namespace WholeCover
variable {K S : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π}
    {C : FreeBase (hallChart S) W.ι} [Fintype C.ι]
    {b : (Sp (MvPolynomial C.ι S.E)).pt ℂ} {y : C.forget.An b}
    (a : SectionAt (W := W) y)

theorem SectionAt.drift_origin {x : C.Y.Pt} (hx : y.val = C.Y.H.seat x) (ht : x C.t = 0) :
    ∀ᶠ t in 𝓝 (0:ℂ), (a.j t).val = C.Y.H.seat (Disk.axis C.toCurveInduction x t) := by
  have normal : Normal (C := C) (R := (Classical.choose (a.join a))) (fun _ => x) :=
    fun i => ((a.join a).choose_spec.1 i).trans hx
  let R := (a.join a).choose
  have n : Continuous (fun t : ℂ => normal.points (0,t)) :=
    normal.cont.comp (continuous_const.prodMk continuous_id)
  have z : normal.points (0,0) = x := normal.zero 0
  obtain ⟨D⟩ := coordinates C.toCurveInduction ht (c := 1) (by simp)
  have k : ∀ t, other C.toCurveInduction (normal.points (0,t)) = other C.toCurveInduction x := by
    intro t
    have e : (Sp.map C.axes).pt (R.j (0,t)) = (Sp.map C.axes).pt (C.Y.H.seat x) :=
      (R.axis (0,t)).trans (((R.axis (0,0)).symm).trans (congrArg C.forget.pt (normal 0)))
    rw [Sp.map_pt,Sp.map_pt] at e
    have q := congrArg Scheme.pt.toRingHom e
    rw [Sp.toRingHom_pt,Sp.toRingHom_pt] at q
    funext i
    have hi := RingHom.congr_fun q (MvPolynomial.X i)
    rw [RingHom.comp_apply,RingHom.comp_apply,FreeBase.axes,MvPolynomial.eval₂Hom_X'] at hi
    change _ = (Sp.pt x.toRingHom).toRingHom _ at hi
    rw [Sp.toRingHom_pt] at hi
    exact hi
  have t := n.tendsto 0
  rw [z] at t
  filter_upwards [t.eventually D.left,ball_mem_nhds (0:ℂ) R.pos,axis_disk D ht] with w e m r
  have tt : normal.points (0,w) C.t = w := normal.time _ _ (mem_ball_zero_iff.mp m)
  change D.F (other C.toCurveInduction (normal.points (0,w)),normal.points (0,w) C.t) = _ at e
  rw [k,tt] at e
  have q : Disk.axis C.toCurveInduction x w = normal.points (0,w) := r.trans e
  rw [q,normal.seat_eq]
  exact ((a.join a).choose_spec.2.1 w).symm

end WholeCover
end JSP1045.Prym
#print axioms JSP1045.Prym.WholeCover.SectionAt.drift_origin
end


/-! The Betti mark of a short horizontal path agrees with the
tangential transport from the original reference ray. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.RayCut
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter _root_.Topology Metric Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open WholeCover Near Bank Disk Lattice.Chart
open scoped unitInterval
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable {D U : Hall} {e : Edge D.A U.A} {x : D.Pt}
    (b : MarkedRay U e x.toRingHom)
    [Current] {n : Type} [Fintype n] [DecidableEq n] (B : ArithmeticSystem 2 U n)

lemma short_ref (u : I) (h : 0 < u) :
    B.tr (b.lift u) (b.lift 1) (e.up (runs b u h) b.runs (.refl _)) = 1 := by
  let d := Set.Icc.convexComb u 1
  have dc : Continuous d := Set.Icc.continuous_convexComb _ _
  have dh (t : I) : 0 < d t := lt_of_lt_of_le h (Set.Icc.le_convexComb unitInterval.le_one' t)
  let p : Path (b.lift u) (b.lift 1) := {
    toFun := b.lift ∘ d
    continuous_toFun := b.cont.comp_continuous dc dh
    source' := by simp [d]
    target' := by simp [d]
  }
  refine Eq.trans ?_ (B.tr_sail _ _ (.mk p))
  apply congrArg (B.tr _ _)
  rw [← Tangent.sail_refl]
  refine Eq.trans ?_ (sail_forget U (p.map U.loc.continuous))
  apply e.up_sail _ _ _ _ (fun i => short b (d i))
  · simp [d]
  · have eq : short b 1 = b.ray := by ext <;> simp [short]
    simp [d,eq]
  · exact fun i => runs b _ (dh i)
  · have ct : Continuous (fun z : I × I => d z.1 * z.2) :=
      (dc.comp continuous_fst).mul continuous_snd
    exact ⟨b.runs.cont.comp ct,b.runs.arg.comp ct.continuousOn (fun _ k => k)⟩

lemma transfer (u : I) (h : 0 < u)
    (a : MarkedRay U e x.toRingHom)
    (p : Path (U.loc (a.lift 1)) (U.loc (b.lift u)))
    (hp : e.up a.runs (runs b u h) (.refl _) = U.sail (.mk p))
    (T : GL n ℚ) (ht : B.tr _ _ (b.up a (.refl _)) = GeneralLinearGroup.map ρ T) :
    B.betti (a.lift 1) (b.lift u) (.mk p) * T = 1 := by
  have k : (e.up a.runs (runs b u h) (.refl _)).trans
      (e.up (runs b u h) b.runs (.refl _)) = a.up b (.refl _) := by
    rw [← e.up_trans,Site.FPath.refl_trans]
    rfl
  have f := congrArg (B.tr (a.lift 1) (b.lift 1)) k
  erw [B.tr_trans _ (b.lift u),short_ref b B u h,one_mul,hp,← ArithmeticSystem.map_betti] at f
  have g : (b.up a (.refl _)).trans (a.up b (.refl _)) = .refl _ :=
    ((e.up_trans b.runs a.runs b.runs _ _).symm.trans
      (congrArg (e.up b.runs b.runs) (Site.FPath.refl_trans _))).trans (e.up_refl b.runs)
  have inj : Injective (GeneralLinearGroup.map (n := n) ρ) :=
    Units.map_injective (Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective)
  apply inj
  erw [map_mul,map_one,f,← ht,← B.tr_trans _ (a.lift 1),g,B.tr_refl]

end JSP1045.Prym.RayCut
#print axioms JSP1045.Prym.RayCut.transfer
end


/-! The physical path at fixed positive time. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.Bank
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter _root_.Topology Metric Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open WholeCover Near Disk Lattice.Chart RayCut
open scoped unitInterval
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {D S : Hall} {b : CurveInduction S} {o : Hom D b.Y.H} {z : o.ψ b.t = 0}
    {x : D.Pt} {r : ℝ} (a : MarkedRay (H b) (basicEdge b o z) x.toRingHom)
    {q : ℂ × I → b.Y.Pt} (cc : ∀ i : I, ∀ᶠ z in 𝓝 ((0:ℂ),i), ContinuousAt q z)
    (tm : ∀ i : I, ∀ᶠ z in 𝓝 ((0:ℂ),i), q z b.t = z.1)
    (origin : ∀ i : I, q (0,i) = o.pt x)
    (arg : ∀ i, a.ray.z i = radial ((i:ℝ)*r))
    (right : ∀ᶠ i in 𝓝 (0:I), (q (rayTime r i,1)).toRingHom = a.ray.point i)

include cc tm origin arg right in
theorem stream [Current] :
    ∀ᶠ i in 𝓝[>] (0:I), ∀ hi : 0 < i,
      ∀ c : MarkedRay (H b) (basicEdge b o z) x.toRingHom,
      (∀ j, (q (rayTime r (i*j),0)).toRingHom = c.ray.point j) →
      (∀ j, c.ray.z j = radial (((i*j:I):ℝ)*r)) →
      ∃ p : Path ((H b).loc (c.lift 1)) ((H b).loc (a.lift i)),
        (∀ h, b.star.loc.pt (p h) = q (rayTime r i,h)) ∧
        (basicEdge b o z).up c.runs (runs a i hi) (.refl _) = (H b).sail (.mk p) := by
  have t : Tendsto (rayTime r) (𝓝 (0:I)) (𝓝 0) :=
    (show Continuous (rayTime r) by unfold rayTime;fun_prop).tendsto' _ _ (by simp [rayTime])
  filter_upwards [uniform_short (t.eventually (uniform_axis (fun j => (cc j).and (tm j)))),
    uniform_short right] with i h k hi c left al
  let m := fun w : I × I => q (rayTime r (i*w.2),w.1)
  have cm : Continuous m := by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    exact (h w.2 w.1).1.comp (f := fun w : I × I => (rayTime r (i*w.2),w.1))
      (show Continuous (fun w : I × I => (rayTime r (i*w.2),w.1)) by unfold rayTime;fun_prop).continuousAt
  obtain ⟨p,e,hp⟩ := localized (b := b) (o := o) (z := z) (Path.refl x)
    c.runs (runs a i hi) m cm left k (fun u => by simp [m,rayTime,origin])
    (fun u v => (h v u).2.trans (h v 0).2.symm) (funext fun j => (al j).trans (arg _).symm)
  refine ⟨p,fun u => by simpa [m] using e u,?_⟩
  change (basicEdge b o z).up c.runs (runs a i hi) (D.sail (.refl x)) = _ at hp
  rwa [Hall.sail_refl] at hp

variable {T J : Hall} {c : CurveInduction T} [Fintype c.ι] {j : Hom J c.Y.H}
    (hz : o.ψ b.t = 0) (e : j.ψ c.t = 0) (w : Pass J D)
    (d : Hom c.Y.H b.Y.H) (v : Pass (H c) (H b))
    (time : d.ψ b.t = c.t) (comm : b.star.loc.comp v.toHom = d.comp c.star.loc)
    (base : d.comp j = o.comp w.toHom) {s : J.Mark}
    (a' : MarkedRay (H c) (basicEdge c j e) (J.loc s).toRingHom)

local notation "dest" => directRay (b := b) (c := c) hz e w d v time comm base a'
theorem stream_end
    (ax : ∀ᶠ i in 𝓝[>] (0:I), Disk.Coordinates.wet c (a'.lift i) = Disk.axis c (j.pt (J.loc s)) (Puiseux.q (a'.ray.z i)))
    (hr : 0 < r) (pos : Positive (x := J.loc s) a' r)
    (right : ∀ᶠ t in 𝓝 (0:ℂ), q (t,1) = d.pt (Disk.axis c (j.pt (J.loc s)) t)) :
    ∀ᶠ i in 𝓝 (0:I), (q (rayTime r i,1)).toRingHom = (dest).ray.point i := by
  have t : Tendsto (rayTime r) (𝓝 (0:I)) (𝓝 0) :=
    (show Continuous (rayTime r) by unfold rayTime;fun_prop).tendsto' _ _ (by simp [rayTime])
  have l : ∀ᶠ i in 𝓝 (0:I), (Disk.axis c (j.pt (J.loc s)) (rayTime r i)).toRingHom =
      a'.ray.point i := by
    have v : ∀ᶠ i in 𝓝 (0:I), 0 < i → Disk.Coordinates.wet c (a'.lift i) =
        Disk.axis c (j.pt (J.loc s)) (Puiseux.q (a'.ray.z i)) := eventually_nhdsWithin_iff.mp ax
    filter_upwards [v] with i h
    rcases eq_or_lt_of_le (unitInterval.nonneg i) with hi | hi
    · have e0 : i = 0 := Subtype.ext hi.symm
      subst i;rw [a'.runs.start,show rayTime r 0 = 0 by simp [rayTime],axis_zero]
      rfl
    have ip : 0 < i := hi
    have hx := h ip
    rw [pos.2,radial_eq (mul_pos hi hr)] at hx
    exact (congrArg Sol.toRingHom hx.symm).trans (a'.loc _ ip).symm
  filter_upwards [t.eventually right,l] with i h hi
  rw [h]
  exact congrArg (fun p => RingHom.comp p d.ψ) hi

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.stream
#print axioms JSP1045.Prym.Bank.stream_end
end


/-! The time-axis homotopy at the reference mark, with the exact
Betti matrices attached at every sufficiently small positive time. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter _root_.Topology Metric Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open WholeCover Near Bank Disk Lattice.Chart RayCut
open scoped unitInterval
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C}
    {E : Z.Split} {o : Hom D Z.C.Y.H} {f : C(D.Pt,(Sp Z.B.A).pt ℂ)}
    {S J : Hall} {c : CurveInduction S} [Fintype c.ι] {j : Hom J c.Y.H}
    (hz : o.ψ Z.C.t = 0) (e : j.ψ c.t = 0) (w : Pass J D)
    (d : Hom c.Y.H Z.C.Y.H) (v : Pass (H c) Z.C.star.U.H)
    (time : d.ψ Z.C.t = c.t) (comm : Z.C.star.loc.comp v.toHom = d.comp c.star.loc)
    (base : d.comp j = o.comp w.toHom) {s : J.Mark}
    (a' : MarkedRay (H c) (basicEdge c j e) (J.loc s).toRingHom)
    (A : Z.Scope F E o f (D.loc (w.lift s)))

local notation "dest" => directRay (b := Z.C.toCurveInduction) (c := c) hz e w d v time comm base a'

theorem Scope.homotopy [Current] [Fintype Z.C.ι]
    {n : Type} [Fintype n] [DecidableEq n] (B : ArithmeticSystem 2 Z.C.star.U.H n)
    (ax : ∀ᶠ i : I in 𝓝[>] (0:I), Disk.Coordinates.wet c (a'.lift i) = Disk.axis c (j.pt (J.loc s)) (Puiseux.q (a'.ray.z i)))
    {r : ℝ} (hr : 0 < r) (pos : Positive (x := J.loc s) a' r) :
    ∃ q : ℂ × I → (Sp Z.C.Y.A).pt ℂ, Vary.Motion (Near.time Z.C) q A.axis.y.val ∧
      (∀ᶠ t in 𝓝 (0:ℂ), q (t,0) = (A.axis.a.j t).val) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), q (t,1) = Z.C.Y.H.seat (d.pt (Disk.axis c (j.pt (J.loc s)) t))) ∧
      ∀ᶠ i : I in 𝓝[>] (0:I), ∀ a : AtRay Z.C o hz (D.loc (w.lift s)), A.RunsAt ((i:ℝ)*r) a →
        ∃ p : Path (Z.finish a) (Z.C.star.U.H.loc (v.lift (a'.lift i))),
        (∀ h, (Sp.map Z.C.star.loc.ψ).pt (Z.C.star.U.H.seat (p h)) = q (rayTime r i,h)) ∧
        ∀ T : GL n ℚ, B.tr _ _ ((dest).up a (.refl _)) = GeneralLinearGroup.map ρ T →
          B.betti (a.lift 1) (v.lift (a'.lift i)) (.mk p) * T = 1 := by
  let x := j.pt (J.loc s)
  have hx : x c.t = 0 := by change J.loc s (j.ψ _) = _;rw [e,map_zero]
  have eq : d.pt x = o.pt (D.loc (w.lift s)) := by
    rw [w.loc_lift]
    exact congrArg (fun g : Hom J Z.C.Y.H => g.pt (J.loc s)) base
  obtain ⟨q,m,k,cc,tm,l,r'⟩ := vary (C := Z.C) (e := c) d time x hx
  have center : A.axis.y.val = Z.C.Y.H.seat (d.pt x) :=
    A.center.trans (congrArg Z.C.Y.H.seat eq.symm)
  have zero : d.pt x Z.C.t = 0 := by change x (d.ψ _) = 0;rw [time,hx]
  have left : ∀ᶠ t in 𝓝 (0:ℂ), Z.C.Y.H.seat (q (t,0)) = (A.axis.a.j t).val := by
    filter_upwards [l,A.axis.a.drift_origin center zero] with t ht hu
    rw [ht,hu]
  refine ⟨Z.C.Y.H.seat ∘ q,by rw [center];exact m,left,
    r'.mono fun _ h => congrArg Z.C.Y.H.seat h,?_⟩
  have right := stream_end (b := Z.C.toCurveInduction) (c := c) hz e w d v time comm base a'
    ax hr pos r'
  have line := stream (b := Z.C.toCurveInduction) (o := o) (z := hz)
    (x := D.loc (w.lift s)) (dest) cc tm (fun i => (k i).trans eq) pos.2 right
  have t : Tendsto (rayTime r) (𝓝 (0:I)) (𝓝 0) :=
    (show Continuous (rayTime r) by unfold rayTime;fun_prop).tendsto' _ _ (by simp [rayTime])
  filter_upwards [line,uniform_short (t.eventually left),self_mem_nhdsWithin] with i g h hi a ha
  have u (j : I) : ((i*j:I):ℝ)*r = j.val*(i.val*r) := by
    change i.val*j.val*r = _
    rw [mul_comm i.val,mul_assoc]
  have l' (j : I) : (q (rayTime r (i*j),0)).toRingHom = a.ray.point j := by
    have d := h j
    have k : rayTime r (i*j) = rayTime (i.val*r) j := by unfold rayTime;rw [u]
    rw [ha.1,← k,← d]
    exact (Sp.toRingHom_pt _).symm
  obtain ⟨p,e,hp⟩ := g hi a l' (fun j => by rw [ha.2,u])
  exact ⟨p,fun h => Z.C.star.loc.seatOfEq (e h),
    RayCut.transfer (x := D.loc (w.lift s)) (dest) B i hi a p hp⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.Scope.homotopy
end
