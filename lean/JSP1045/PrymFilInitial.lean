import JSP1045.PrymFilCircleRows
import JSP1045.PrymFilReady
import JSP1045.PrymFilLanding
import JSP1045.PrymGraphRankAt
import JSP1045.PrymDivRayObserve
import JSP1045.PrymFilOpenCriterion


noncomputable section
set_option maxHeartbeats 450000
namespace JSP1045.Prym.MarkedSmoothing.OpenFace
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter _root_.Topology Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Central Near WholeCover
open scoped unitInterval
local notation "ρ" => algebraMap ℚ ℚ_[2]
local notation "𝓕" => 𝓝[>] (0:ℝ)

variable [Current] {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C}
    {o : Hom D Z.C.Y.H}
    {S : Scheme.{0}} {Y : SFT S} {L : Y.X.Line} {sa : Y.X.Raw}
    {E : DoubleCover L (sa^2)} {hs : L.Reg sa} {f : C(D.Pt,S.pt ℂ)}
    {H : Z.OpenFace F o (Y := Y) E hs f}
    {E₀ : Z.Split} {f₀ : C(D.Pt,(Sp Z.B.A).pt ℂ)}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) Z.cov.curve F.curve)
    (hc : c.Comm c Z.cov.flip F.flip)
    {x : D.Pt} {zero : o.ψ Z.C.t = 0}
    {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {B : ArithmeticSystem 2 Z.C.star.U.H m} (M : AntiMarking Z.cov.curve Z.cov.flip B)
    (U : H.Probe E₀ f₀ x) (D₀ : Matrix m k ℚ)
    (b : AtRay Z.C o zero x)
    {J : Hall} {W : SchFT J.A} {j : W ⟶ W} {R : ArithmeticSystem 2 J k}
    (N₁ : AntiMarking W j R) (v : Pass J Z.C.star.U.H)
    (d : SFT.Cart (Sp.map v.ψ) W Z.cov.curve)
    {s₀ : J.Mark} (co : ∀ w, M.pulledCoord v d s₀ (D₀ *ᵥ w) = (N₁.coord s₀ w).val)
    [Smooth W.π] [IsProjective W.π] (hd : d.Comm d j Z.cov.flip)
    {p : C(F.curve.X.pt ℂ,ℂ)} {q : ℂ × I → (Sp Z.C.Y.A).pt ℂ}
    (a : ℝ → J.Mark)

def Probe.Paths (q : ℂ × I → (Sp Z.C.Y.A).pt ℂ) :=
  ∀ᶠ ε : ℝ in 𝓕, ∀ t : AtRay Z.C o zero x, U.RunsAt (ε^2) t →
    ∃ r : Path (Z.finish t) (Z.C.star.U.H.loc (v.lift (a ε))),
    (∀ h, (Sp.map Z.C.star.loc.ψ).pt (Z.C.star.U.H.seat (r h)) = q ((ε:ℂ)^2,h)) ∧
    ∀ T : GL m ℚ, B.tr _ _ (b.up t (.refl _)) = GeneralLinearGroup.map ρ T →
      B.betti (t.lift 1) (v.lift (a ε)) (.mk r) * T = 1

variable (paths : U.Paths (B := B) b v a q)
    [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)

include paths dim in
lemma Probe.ends : ∀ᶠ ε : ℝ in 𝓕,
    q ((ε:ℂ)^2,1) = (Sp.map v.ψ ≫ Sp.map Z.C.star.loc.ψ).pt (J.seat (J.loc (a ε))) := by
  have sq : Tendsto (fun x : ℝ => x^2) 𝓕 𝓕 := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (show Tendsto (fun x : ℝ => x) 𝓕 (𝓝 0) from
      tendsto_id.mono_right nhdsWithin_le_nhds).pow 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sq_pos_of_pos (show 0 < x from hx)
  filter_upwards [sq.eventually (U.full.available dim zero),paths] with ε h hx
  obtain ⟨t,ht⟩ := h
  obtain ⟨r,pr,_⟩ := hx t ht
  rw [← pr 1,Path.target,pt.pt_comp]
  exact congrArg (Sp.map Z.C.star.loc.ψ).pt (v.seatOfEq (v.loc_lift (a ε)).symm).symm

include paths dim co hd in
theorem Probe.rows (ca : ∀ᶠ ε : ℝ in 𝓕, ContinuousAt a ε)
    (L₀ : Vary.Loop p F.curve.π.pt q) (l : LiftedLoop (F.proj U.full.axis.a))
    (le : l.r ≤ L₀.r) (left : ∀ u t, F.above U.full.axis.a (l.f (u,t)) =
      L₀.f ((⟨u.val,u.prop.1,lt_of_lt_of_le u.prop.2 le⟩,0),t)) :
    ∃ r : k → ℚ, N₁.OnEdge (d.comp c) L₀ a r ∧
      Measured (F.exchange_proj U.full.axis.a) U.A (V := U.V)
        (fun ε => U.frame c hc M D₀ b (ε^2)) r l := by
  have st : (single W).Stiff (SFT.anOver _) J.seat :=
    Cell.stiff_of_smooth _ _ (fun _ => IsProjective.isProper W.π)
      (fun _ => inferInstanceAs (Smooth W.π))
  obtain ⟨r,hr⟩ := N₁.read_near (d.comp c) L₀ ca (U.ends b v a paths dim) st
  refine ⟨r,hr,(hr.and paths).mono ?_⟩
  intro ε f g J₀ φ fr w
  let g' := f.1.choose
  let γ := f.1.choose_spec.choose_spec.choose
  have eq := f.1.choose_spec.choose_spec.choose_spec
  let t := fr.choose
  let ht := fr.choose_spec.choose
  let T := fr.choose_spec.choose_spec.choose
  have ts := fr.choose_spec.choose_spec.choose_spec
  let u := (f.2 t ht).choose
  have us := (f.2 t ht).choose_spec
  have cmp := F.measured_loop (X := Z.Z.bar) (P := Z.cov) (x := t.lift 1) (t := a ε)
    c hc U.full.axis.a M N₁ v d D₀ co hd L₀ l (U.full.end_time ht) g g'
    (left ⟨ε,g⟩) γ eq.1 u us.1 T (us.2 T ts.1) w
  exact (congrArg (fun r => r ⬝ᵥ w) eq.2.symm).trans (cmp.trans
    (congrArg (fun y => loopValue (l.nearby g) y.val) (ts.2 w).symm))

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.rows
end




/-! The two positive-radius realizations have the same endpoint
comparison, even when the new axis is moved inside the old family. -/
noncomputable section
set_option maxHeartbeats 380000
namespace JSP1045.Prym.MarkedSmoothing.OpenFace
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter _root_.Topology Metric Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open WholeCover Near Bank Disk Lattice.Chart RayCut
open scoped unitInterval
local notation "ρ" => algebraMap ℚ ℚ_[2]
local notation "𝓕" => 𝓝[>] (0:ℝ)

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C}
    {E : Z.Split} {o : Hom D Z.C.Y.H} {f : C(D.Pt,(Sp Z.B.A).pt ℂ)}
    {S J : Hall} {c : CurveInduction S} [Fintype c.ι] {j : Hom J c.Y.H}
    (hz : o.ψ Z.C.t = 0) (e : j.ψ c.t = 0) (w : Pass J D)
    (d : Hom c.Y.H Z.C.Y.H) (v : Pass (H c) Z.C.star.U.H)
    (time : d.ψ Z.C.t = c.t) (comm : Z.C.star.loc.comp v.toHom = d.comp c.star.loc)
    (base : d.comp j = o.comp w.toHom) {s : J.Mark}
    (a' : MarkedRay (H c) (basicEdge c j e) (J.loc s).toRingHom)
    {S' : Scheme.{0}} {Y : SFT S'} {L : Y.X.Line} {sa : Y.X.Raw}
    {E' : DoubleCover L (sa^2)} {hs : L.Reg sa} {f' : C(D.Pt,S'.pt ℂ)}
    {A : Z.OpenFace F o (Y := Y) E' hs f'}
    (U : A.Probe E f (D.loc (w.lift s)))

local notation "dest" => directRay (b := Z.C.toCurveInduction) (c := c) hz e w d v time comm base a'

theorem Probe.axial_paths [Current] [Fintype Z.C.ι]
    {n : Type} [Fintype n] [DecidableEq n] (B : ArithmeticSystem 2 Z.C.star.U.H n)
    (ax : Axial (b := c) (x := J.loc s) a') :
    ∃ (q : ℂ × I → (Sp Z.C.Y.A).pt ℂ) (i : ℝ → I),
      Vary.Motion (Near.time Z.C) q U.full.axis.y.val ∧
      (∀ᶠ t in 𝓝 (0:ℂ), q (t,0) = (U.full.axis.a.j t).val) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), q (t,1) = Z.C.Y.H.seat (d.pt (Disk.axis c (j.pt (J.loc s)) t))) ∧
      Tendsto i 𝓕 (𝓝[>] (0:I)) ∧
      (∀ᶠ ε : ℝ in 𝓕, a'.ray.z (i ε) = Bank.radial (ε^2)) ∧
      (∀ᶠ ε : ℝ in 𝓕, ContinuousAt (fun t => a'.lift (i t)) ε) ∧
      U.Paths (B := B) (dest) v (fun t => a'.lift (i t)) q := by
  obtain ⟨r,hr,pos⟩ := ax.2
  obtain ⟨q,mot,origin,endpt,paths⟩ :=
    U.full.homotopy hz e w d v time comm base a' B ax.1 hr pos
  obtain ⟨i,ti,hi⟩ := JSP1045.Prym.Graph.positive_index hr
  refine ⟨q,i,mot,origin,endpt,ti,hi.mono fun ε h =>
    (pos.2 _).trans (congrArg Bank.radial h),?_,?_⟩
  · filter_upwards [ti.eventually eventually_mem_nhdsWithin,
      AntiMarking.continuous_positive_index hr hi] with ε he ca
    exact (isOpen_Ioi.continuousOn_iff.mp a'.cont he).comp ca
  refine ((ti.eventually paths).and hi).mono ?_
  intro ε pair t ht
  have ph := pair.1
  unfold rayTime at ph
  rw [pair.2,Complex.ofReal_pow] at ph
  exact ph t ht

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.axial_paths
end





/-! The near-fiber comparison in the coordinates selected by the
two open marks, with the positive square root as parameter. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 780000
namespace JSP1045.Prym.NodeOrbit.Family.Landing
open Matrix Module Filter _root_.Topology
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central OpenBundle MarkedSmoothing Near
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {D : F.CompleteSplit} {E : F.Split}
    {L T : Hall} {Y : SNC L.A} {ι : Type} {y : ι → (base (Sp L.A) ⟶ Y.U)}
    {n : ℕ} {Z : MarkedSmoothing Y y n} {A : WholeCover Z.W Z.u Z.C}
    {o : Hom T Z.C.Y.H} {q : Pass T F.a.J}
    {D' : Z.CompactSplit} {B : A.Face Z.m.transverse.sr D' o.ψ}
    {k : Cart (Sp.map q.ψ) B.Z F.Z.bar}
    {c : Common k D F.m.transverse.sr B.E (Z.m.transverse.sr.pull B.b.hom)}
    (R : F.Landing D E Z A o q B k c)
    {x : T.Pt} {ax : Z.TimeAxis} (center : ax.y.val = Z.C.Y.H.seat (o.pt x))


variable [Current] [StiffGeometry]
    {m l r : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l] [Fintype r]
    {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    {H : ArithmeticSystem 2 Z.C.star.U.H m}
    (v : SFT.Cart (Sp.map Z.C.star.loc.ψ) Z.cov.curve A.curve)
    (hv : v.Comm v Z.cov.flip A.flip)
    (M₀ : AntiMarking Z.cov.curve Z.cov.flip H)
    (U : R.face.Probe E₀ f₀ x)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)
    (D₀ : Matrix m r ℚ) (bij : Function.Bijective D₀.mulVec)
    (dim : ∀ z, X.U.π.rdim z = 1)
    (d : ∀ z, Y.U.π.rdim z = 1) (pc : PathConnectedSpace (Y.U.pt (L.seat (L.loc L.zero))))
    {zero : o.ψ Z.C.t = 0} (b : AtRay Z.C o zero x)

local notation "ρ" => algebraMap ℚ ℚ_[2]

local notation "target" => F.targetMap q x
local notation "marked" => overQ (OpenFace.coords v M₀ θ D₀ b R.face E₀ f₀)
local notation "sc" => U.full.axis.a
local notation "test" => fun ε : ℝ => U.frame v hv M₀ D₀ b (ε^2)
local notation "𝓕" => 𝓝[>] (0:ℝ)

lemma tendsto_sq_pos : Tendsto (fun x : ℝ => x ^ 2) 𝓕 𝓕 := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using (show Tendsto (fun x : ℝ => x) 𝓕 (𝓝 0) from
    tendsto_id.mono_right nhdsWithin_le_nhds).pow 2,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact sq_pos_of_pos (show 0 < x from hx)

variable [DecidableEq r]
variable (pc₀ : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (P : Matrix r r ℚ)
    (hi : D₀.map ρ * (1 + P.map ρ) = (H.tr _ _ b.inertia).val * D₀.map ρ)

include bij d hi θ in
theorem available_frames : ∀ᶠ ε : ℝ in 𝓕, ∃ J φ, (test) ε J φ ∧
    ∀ t w, (marked) t w ↔ J.Rel (φ t).val (moved E F.regular target U.g (θ w)) := by
  refine (tendsto_sq_pos.eventually
    ((U.probe_log v hv M₀ θ D₀ bij d b P hi).and
      (U.gain.and (U.full.available d zero)))).mono ?_
  intro ε ok
  let J := Classical.choice ok.2.1
  let a := ok.2.2.choose
  let ha := ok.2.2.choose_spec
  let cr := ok.1 J a ha
  exact ⟨J,cr.choose_spec.2.choose,⟨a,ha,cr.choose,cr.choose_spec.1,cr.choose_spec.2.choose_spec.1⟩,
    cr.choose_spec.2.choose_spec.2.2⟩

include bij d dim pc pc₀ hi in
theorem detected_frames
    (χ : (nodes (X := F.Z.bar) D F.m.transverse.sr).pt target → ℚ)
    {x₁ x₂ : (nodes (X := F.Z.U) E F.regular).pt target}
    (diff : ∀ z w, (glue D F.m.transverse.sr).an target z =
        F.Z.j.an _ ((glue E F.regular).an _ x₁) →
      (glue D F.m.transverse.sr).an target w =
        F.Z.j.an _ ((glue E F.regular).an _ x₂) → χ w ≠ χ z) :
    letI := F.full_discrete D dim target
    let z := nodeClass D F.m.transverse.sr target χ
    ∀ᶠ ε : ℝ in 𝓕, ∃ J φ, (test) ε J φ ∧
      (∀ w, φ (P *ᵥ w) = J.logMinus (A.exchange_proj sc) (φ w)) ∧
      ∀ z₀, (φ z₀).val = J.S (moved D F.m.transverse.sr target
          (R.full U.full.center) z) →
        z₀ ≠ 0 ∧ P *ᵥ z₀ = 0 ∧ z₀ ∈ P.mulVecLin.range ∧
        ∃ w, (marked) z₀ w ∧ w ≠ 0 ∧ forgetB _ ℚ 1 (glue E F.regular) (θ w) = 0 := by
  letI := F.full_discrete D dim target
  have h := R.retained U θ dim pc₀ χ (x₁ := x₁) (x₂ := x₂) diff
  let w := h.2.2.choose
  have hw := h.2.2.choose_spec
  have ok := U.ready v hv M₀ θ D₀ bij d b pc D F.m.transverse.sr target
    (R.full U.full.center) (R.full_deck U.full.center)
    (compact_dim F.Z (Star.face_dim (F := F) dim)) P hi
    (nodeClass (X := F.Z.bar) D F.m.transverse.sr target χ) h.1 h.2.1 w hw.2.2
  exact (tendsto_sq_pos.eventually ok).mono fun _ g =>
    let out := g.choose_spec.choose_spec
    ⟨g.choose,g.choose_spec.choose,out.1,out.2.1,fun y hy =>
      let eq := out.2.2 y hy
      ⟨eq.1,eq.2.1,eq.2.2.1,w,eq.2.2.2,hw.1,hw.2.1⟩⟩

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.available_frames
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.detected_frames
end
