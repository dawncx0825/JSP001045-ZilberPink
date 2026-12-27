import JSP1045.PrymDivSplice
import JSP1045.PrymDivTwinLift

/-! Read a global limit by gluing the two branchwise formulas. The
only information needed on their overlap is the limiting transition
function. Paths at the central fibre need not be smooth. -/
noncomputable section
set_option maxHeartbeats 155000
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval
local notation "𝓕" => 𝓝[>] (0:ℝ)

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X,ℂ)} {d : C(X,X)}
    {base : X → B} {q : ℂ × I → B} {N : Set X}
    {K : LoopKit p base q d N} {U V : Set X} {L : Loop p base q}
    {Z : ℝ → Type} [∀ ε, TopologicalSpace (Z ε)]
    {j : ∀ ε, Z ε → X} {c b : ∀ ε, (cochain ℂ (Z ε)).E 1}
    {u v w f : Strip X} {A B₀ C₀ D : ℝ → ℂ}

variable {Y : Type} [TopologicalSpace Y] {h : ℝ → ℂ} {z : ∀ ε, cohom ℂ (Z ε) 1}
    {i : Y → X} {a r : (cochain ℂ Y).E 1} {g : X → ℂ}

def Border (j : ∀ ε, Z ε → X) (c b : ∀ ε, (cochain ℂ (Z ε)).E 1)
    (U V : Set X) (g : X → ℂ) : Prop :=
  ∀ (s t : ℝ → X), Tendsto s 𝓕 (𝓝 (s 0)) → Tendsto t 𝓕 (𝓝 (t 0)) →
    s 0 ∈ U ∩ V → t 0 ∈ U ∩ V →
    ∃ D : ℝ → ℂ, Tendsto D 𝓕 (𝓝 (g (t 0) - g (s 0))) ∧
      ∀ᶠ ε in 𝓕, ∀ {x y : Z ε} (γ : Path x y), j ε x = s ε → j ε y = t ε →
        pathEval γ (c ε) - pathEval γ (b ε) = D ε

lemma Border.flip (h : Border j c b U V g) : Border j b c V U (-g) := by
  intro s t m n a b'
  obtain ⟨D,l,e⟩ := h s t m n ⟨a.2,a.1⟩ ⟨b'.2,b'.1⟩
  refine ⟨fun ε => -D ε,by simpa only [Pi.neg_apply,neg_sub_neg,neg_sub] using l.neg,?_⟩
  filter_upwards [e] with ε r x y γ hx hy
  rw [← r γ hx hy,neg_sub]

lemma Meets.at_zero (uv : Meets u v) : u (0,1) 1 = v (0,1) 0 :=
  uv.self_of_nhdsWithin (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl) 1

lemma middle (hd : MapsTo d U U) (hv : MapsTo d V V)
    (l : ChartPart K U u) (m : ChartPart K V v) (r : ChartPart K U w)
    (uv : Meets u v) (vw : Meets v w) :
    v (0,1) 0 ∈ U ∩ V ∧ v (0,1) 1 ∈ U ∩ V := by
  exact ⟨⟨uv.at_zero ▸ l.center hd 1,m.center hv 0⟩,
    ⟨vw.at_zero.symm ▸ r.center hd 0,m.center hv 1⟩⟩

lemma Border.window (step : Border j c b U V g) (hd : MapsTo d U U) (hv : MapsTo d V V)
    (l : ChartPart K U u) (m : ChartPart K V v) (r : ChartPart K U w)
    (uv : Meets u v) (vw : Meets v w)
    (eq : ∀ e t, L.f (e,t) = splice u (splice v w) (e.1.val,e.2) t) :
    ∃ D, Tendsto D 𝓕 (𝓝 (g (v (0,1) 1) - g (v (0,1) 0))) ∧ Jump Z j c b v D := by
  obtain ⟨sv,tv⟩ := Loop.entry_exit eq uv
  obtain ⟨s,t⟩ := middle hd hv l m r uv vw
  obtain ⟨D,q,k⟩ := step _ _ sv tv s t
  refine ⟨D,q,?_⟩
  filter_upwards [k] with ε z x y γ hγ
  exact z γ (by simpa using hγ 0) (by simpa using hγ 1)

theorem Border.slow (step : Border j c b U V g) (hd : MapsTo d U U) (hv : MapsTo d V V)
    (hl : L.Located K U V) (read : Reading j z L h)
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε) ∧ (cochain ℂ (Z ε)).cl (c ε) = z ε)
    (hb : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (b ε) ∧ (cochain ℂ (Z ε)).cl (b ε) = z ε)
    (left : ∀ f, ChartPart K U f → HasSlow Z j c f)
    (right : ∀ f, ChartPart K V f → HasSlow Z j b f) : Neck.Slow h := by
  refine hl.slow read hc hb left right ?_
  intro u v w l m r uv vw eq
  obtain ⟨D,k,jump⟩ := step.window hd hv l m r uv vw eq
  exact ⟨D,jump,.of_limit k⟩

def CentralTrace (j : ∀ ε, Z ε → X) (c : ∀ ε, (cochain ℂ (Z ε)).E 1)
    (K : LoopKit p base q d N) (U : Set X) (i : Y → X) (a : (cochain ℂ Y).E 1) : Prop :=
  ∀ f, ChartPart K U f → ∀ {x y : Y} (γ : Path x y), (∀ t, i (γ t) = f (0,1) t) →
    HasLimit Z j c f (pathEval γ a)

def Junction (i : Y → X) (a r : (cochain ℂ Y).E 1) (U V : Set X) (g : X → ℂ) : Prop :=
  ∀ {x y : Y} (γ : Path x y), i x ∈ U ∩ V → i y ∈ U ∩ V →
    pathEval γ a - pathEval γ r = g (i y) - g (i x)

lemma Junction.flip (step : Junction i a r U V g) : Junction i r a V U (-g) := by
  intro x y γ hx hy
  rw [← neg_sub (pathEval γ a),step γ ⟨hx.2,hx.1⟩ ⟨hy.2,hy.1⟩]
  simp only [Pi.neg_apply]
  abel

lemma Reading.limit {x : Y} (γ : Path x x) (read : Reading j z L h)
    (eq : ∀ e t, L.f (e,t) = f (e.1.val,e.2) t)
    (cy : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε) ∧ (cochain ℂ (Z ε)).cl (c ε) = z ε)
    (ha : (cochain ℂ Y).Cycle a)
    (lim : HasLimit Z j c f (pathEval γ a)) :
    Tendsto h 𝓕 (𝓝 (loopValue γ ((cochain ℂ Y).cl a))) := by
  rw [loopValue_cl _ ha]
  obtain ⟨v,k,q⟩ := lim
  exact k.congr' (read.value eq cy q).symm

theorem Border.limit (step : Border j c b U V g) (hd : MapsTo d U U) (hv : MapsTo d V V)
    (hl : L.Located K U V) (read : Reading j z L h)
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε) ∧ (cochain ℂ (Z ε)).cl (c ε) = z ε)
    (hb : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (b ε) ∧ (cochain ℂ (Z ε)).cl (b ε) = z ε)
    (ha : (cochain ℂ Y).Cycle a) (hr : (cochain ℂ Y).Cycle r)
    (cl : (cochain ℂ Y).cl a = (cochain ℂ Y).cl r)
    (junction : Junction i a r U V g)
    (left : CentralTrace j c K U i a) (right : CentralTrace j b K V i r)
    {x : Y} (γ : Path x x)
    (eγ : ∀ t, i (γ t) = L.f ((⟨0,le_rfl,L.pos⟩,1),t)) :
    Tendsto h 𝓕 (𝓝 (loopValue γ ((cochain ℂ Y).cl a))) := by
  obtain ⟨f,sp,e⟩ := hl
  have target (t) : i (γ t) = f (0,1) t := (eγ t).trans (e _ _)
  rcases sp with s|s|⟨u,v,w,l,m,n,uv,vw,rfl⟩
  · exact read.limit γ e hc ha (left _ s γ target)
  · rw [cl]
    exact read.limit γ e hb hr (right _ s γ target)
  obtain ⟨D,s,t⟩ := step.window hd hv l m n uv vw e
  apply read.limit γ e hc ha
  have e' : u (0,1) 1 = splice v w (0,1) 0 := by rw [splice_left,uv.at_zero]
  obtain ⟨x',α,β,rfl,rα,rβ⟩ := split_path (j := i) γ e' target
  obtain ⟨y',β,δ,rfl,rβ,rδ⟩ := split_path (j := i) β vw.at_zero rβ
  obtain ⟨h₀,h₁⟩ := middle hd hv l m n uv vw
  have s₀ : i x' = v (0,1) 0 := by simpa using rβ 0
  have s₁ : i y' = v (0,1) 1 := by simpa using rβ 1
  have k := junction β (s₀.symm ▸ h₀) (s₁.symm ▸ h₁)
  rw [s₀,s₁] at k
  have val : pathEval β a = pathEval β r + (g (v (0,1) 1) - g (v (0,1) 0)) := by
    rw [← k]
    abel
  rw [pathEval_trans ha,pathEval_trans ha,val]
  exact (left _ l α rα).cross (right _ m β rβ) (left _ n δ rδ) uv vw
    (hc.mono fun _ q => q.1) t s

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.Border.slow
#print axioms JSP1045.Prym.Near.Vary.Border.limit
end

/-! A continuous function on the common trace on one coefficient
fibre suffices to evaluate the transition of two representatives. -/
noncomputable section
set_option maxHeartbeats 145000
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set
open OAI.NumberTheory.Transcendence Betti
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {X : Type} [TopologicalSpace X] {W U V : Set X} {G : X → ℂ}
    {Z : ℝ → Type} [∀ ε, TopologicalSpace (Z ε)]
    {j : ∀ ε, Z ε → X} {c b : ∀ ε, (cochain ℂ (Z ε)).E 1}

lemma edge_value (hw : IsClosed W) (hu : IsOpen U)
    (h : ContinuousOn G (W ∩ U)) (s : ℝ → X) (hs : Tendsto s 𝓕 (𝓝 (s 0)))
    (u : s 0 ∈ U) :
    ∃ v : ℝ → ℂ, Tendsto v 𝓕 (𝓝 (G (s 0))) ∧ ∀ᶠ ε in 𝓕, s ε ∈ W → v ε = G (s ε) := by
  classical
  by_cases w : s 0 ∈ W
  · let f : ℝ → X := fun ε => if s ε ∈ W then s ε else s 0
    have lim : Tendsto f 𝓕 (𝓝 (s 0)) := by
      apply tendsto_def.mpr
      intro A k
      filter_upwards [hs.eventually k] with ε he
      exact show f ε ∈ A by unfold f; split; exact he; exact mem_of_mem_nhds k
    have sub : Tendsto f 𝓕 (𝓝[W ∩ U] (s 0)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨lim,?_⟩
      filter_upwards [hs.eventually (hu.mem_nhds u)] with ε he
      unfold f
      split
      · exact ⟨by assumption,he⟩
      · exact ⟨w,u⟩
    refine ⟨G ∘ f,(h _ ⟨w,u⟩).tendsto.comp sub,?_⟩
    exact Eventually.of_forall fun ε e => by simp [f,e]
  refine ⟨fun _ => G (s 0),tendsto_const_nhds,?_⟩
  filter_upwards [hs.eventually (hw.isOpen_compl.mem_nhds w)] with ε he k
  exact False.elim (he k)

theorem Border.of_continuous (hw : IsClosed W) (hu : IsOpen U) (hv : IsOpen V)
    (h : ContinuousOn G (W ∩ (U ∩ V)))
    (e : ∀ᶠ ε in 𝓕, (∀ x, j ε x ∈ W) ∧ ∀ {x y : Z ε} (γ : Path x y),
      j ε x ∈ U ∩ V → j ε y ∈ U ∩ V →
      pathEval γ (c ε) - pathEval γ (b ε) = G (j ε y) - G (j ε x)) :
    Border j c b U V G := by
  intro s t hs ht u v
  have o := hu.inter hv
  obtain ⟨a,ha,ea⟩ := edge_value hw o h s hs u
  obtain ⟨b₀,hb,eb⟩ := edge_value hw o h t ht v
  refine ⟨_,hb.sub ha,?_⟩
  filter_upwards [e,ea,eb,hs.eventually (o.mem_nhds u),ht.eventually (o.mem_nhds v)]
    with ε h p q l r x y γ sx ty
  rw [h.2 γ (sx.symm ▸ l) (ty.symm ▸ r),sx,ty,p (sx ▸ h.1 x),q (ty ▸ h.1 y)]

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.Border.of_continuous

namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Function Set Topology
open OAI.NumberTheory.Transcendence Analytic
variable {S T : Scheme.{0}} {P : SFT S} {A : SFT T} {σ : S ⟶ T}
    {Y : Scheme.{0}} (a : SFT.Cart σ P A) (d : Y ⟶ A.X) (w : S.pt ℂ)

/-- The part of the total space lying above fixed coefficients. -/
def fixedPart (d : Y ⟶ A.X) (b : T.pt ℂ) : Set (Y.pt ℂ) :=
  {y | A.π.pt (d.pt y) = b}

lemma fixedPart_closed [T2Space (T.pt ℂ)] (b : T.pt ℂ) :
    IsClosed (fixedPart (A := A) d b) :=
  isClosed_eq (A.π.continuous_pt.comp d.continuous_pt) continuous_const

def projectPart : fixedPart (A := A) d (σ.pt w) → P.pt w :=
  fun y => (a.ptHomeo (s := w) rfl).symm ⟨d.pt y.val,y.prop⟩

lemma projectPart_cts : Continuous (projectPart a d w) :=
  (a.ptHomeo (s := w) rfl).symm.continuous.comp
    ((d.continuous_pt.comp continuous_subtype_val).subtype_mk _)

lemma projectPart_eq (y : fixedPart (A := A) d (σ.pt w)) :
    a.hom.pt (projectPart a d w y).val = d.pt y.val :=
  congrArg Subtype.val ((a.ptHomeo (s := w) rfl).apply_symm_apply _)

open scoped Classical in
def crossingValue (s : A.X.Raw) (y : Y.Raw) (f : P.X.Raw) (z : Y.pt ℂ) : ℂ :=
  if h : z ∈ fixedPart (A := A) d (σ.pt w) then
    2 * z.eval (rootRatio d s y) * (projectPart a d w ⟨z,h⟩).val.eval f
  else 0

lemma crossingValue_at (s : A.X.Raw) (y : Y.Raw) (f : P.X.Raw)
    (z : fixedPart (A := A) d (σ.pt w)) :
    crossingValue a d w s y f z.val =
      2 * z.val.eval (rootRatio d s y) * (projectPart a d w z).val.eval f := by
  rw [crossingValue,dif_pos z.prop]

lemma crossingValue_cont {L : A.X.Line} {s : A.X.Raw} {y : Y.Raw} {f : P.X.Raw}
    (hs : L.Reg s) (hy : (d.lineMap L).Reg y) {U : Set (Y.pt ℂ)}
    (good : ∀ z : fixedPart (A := A) d (σ.pt w), z.val ∈ U →
      IsUnit (s (d z.val.support)) ∧ P.X.RegAt (projectPart a d w z).val.support f) :
    ContinuousOn (crossingValue a d w s y f) (fixedPart (A := A) d (σ.pt w) ∩ U) := by
  let I := fixedPart (A := A) d (σ.pt w) ∩ U
  let z : I → fixedPart (A := A) d (σ.pt w) := fun t => ⟨t.val,t.prop.1⟩
  have cz : Continuous z := continuous_subtype_val.subtype_mk _
  let r : I → P.X.pt ℂ := fun t => (projectPart a d w (z t)).val
  have cr : Continuous r := continuous_subtype_val.comp ((projectPart_cts a d w).comp cz)
  apply continuousOn_iff_continuous_restrict.mpr
  have h : Continuous (fun t : I => 2 * t.val.eval (rootRatio d s y) * (r t).eval f) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨hu,hf⟩ := good (z t) t.prop.2
    exact (continuousAt_const.mul ((pt.continuousAt_eval (x := t.val)
      (Y.regAt_𝒪.mp (root_regular hs hy hu))).comp continuousAt_subtype_val)).mul
        ((pt.continuousAt_eval (x := r t) hf).comp cr.continuousAt)
  exact h.congr fun t => (crossingValue_at a d w s y f (z t)).symm

lemma ratio_at (s : A.X.Raw) (y : Y.Raw) (z : Y.pt ℂ)
    (u : IsUnit (s (d z.support))) :
    z.eval (d.rawMap s) * z.eval (rootRatio d s y) = z.eval y := by
  change z.evalOs (d.mapOs z.support (s (d z.support))) *
    z.evalOs (d.mapOs z.support (recip s (d z.support)) * y z.support) = z.evalOs (y z.support)
  rw [← map_mul,← mul_assoc,← map_mul,recip_eq u,map_one,one_mul]

lemma ratio_compare {R : Type} [CommRing R] {X Y' : SchFT R}
    (p : Y' ⟶ X) (q : X.X ⟶ P.X) (l : Y'.X ⟶ Y)
    (s : A.X.Raw) (y : Y.Raw) (z : Y'.X.pt ℂ)
    (eq : d.pt (l.pt z) = a.hom.pt (q.pt (p.hom.pt z)))
    (u : IsUnit (s (d (l.pt z).support))) :
    z.eval (rootRatio p.hom (q.rawMap (a.hom.rawMap s)) (l.rawMap y)) =
      (l.pt z).eval (rootRatio d s y) := by
  have hm : IsUnit ((l.pt z).eval (d.rawMap s)) :=
    (u.map (d.mapOs _)).map (l.pt z).evalOs
  have he : (l.pt z).eval (d.rawMap s) =
      z.eval (p.hom.rawMap (q.rawMap (a.hom.rawMap s))) := by
    rw [← pt.eval_pt,eq,pt.eval_pt,pt.eval_pt,pt.eval_pt]
  apply hm.mul_left_cancel
  rw [ratio_at d s y _ u,he]
  have hu : IsUnit ((q.rawMap (a.hom.rawMap s)) (p.hom z.support)) := by
    have h := (congrArg pt.support eq)
    change d (l.pt z).support = a.hom (q (p.hom z.support)) at h
    rw [h] at u
    exact (u.map (a.hom.mapOs _)).map (q.mapOs _)
  rw [ratio_at p.hom _ _ z hu,pt.eval_pt]

theorem crossingValue_overlap {R : Type} [CommRing R] {X Y' : SchFT R}
    (p : Y' ⟶ X) (q : X.X ⟶ P.X) (l : Y'.X ⟶ Y)
    (s : A.X.Raw) (y : Y.Raw) (f : P.X.Raw) (z : Y'.X.pt ℂ)
    (eq : d.pt (l.pt z) = a.hom.pt (q.pt (p.hom.pt z)))
    (atw : P.π.pt (q.pt (p.hom.pt z)) = w)
    (u : IsUnit (s (d (l.pt z).support))) :
    z.eval (overlap p (q.rawMap (a.hom.rawMap s)) (l.rawMap y) (q.rawMap f)) =
      crossingValue a d w s y f (l.pt z) := by
  have hz : l.pt z ∈ fixedPart (A := A) d (σ.pt w) := by
    change A.π.pt (d.pt _) = _
    rw [eq,← pt.pt_comp,a.over,pt.pt_comp,atw]
  have e : (projectPart a d w ⟨l.pt z,hz⟩).val = q.pt (p.hom.pt z) :=
    a.pb.pt_ext ((projectPart_eq a d w _).trans eq)
      ((projectPart a d w ⟨l.pt z,hz⟩).property.trans atw.symm)
  rw [overlap,map_add,map_mul,ratio_compare a d p q l s y z eq u,crossingValue,dif_pos hz,e,
    pt.eval_pt,pt.eval_pt,pt.eval_pt,← two_mul,mul_assoc]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.crossingValue_cont
#print axioms JSP1045.Prym.Graph.crossingValue_overlap
end
