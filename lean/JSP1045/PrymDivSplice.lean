import JSP1045.PrymDivComplexRead
import JSP1045.PrymLoopKit
import JSP1045.PrymNodePieces
import JSP1045.PrymNodeSplit
import OAI.NumberTheory.Transcendence.Cell.RelativePeriods

/-! Formula for periods of loops covered by two patches. A change of
primitive contributes its value at the exit minus the value at entry. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT Filter _root_.Topology Set
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds.MarkedSystems
open scoped unitInterval
local notation "𝓕" => 𝓝[>] (0:ℝ)

namespace AntiMarking
variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : SchFT H.A} {j : X ⟶ X} {R : ArithmeticSystem 2 H n}
    (M : AntiMarking X j R)
    {S : Scheme.{0}} {Y : SFT S} {e : Sp H.A ⟶ S} (c : Cart e X Y)
    {p : C(Y.X.pt ℂ,ℂ)} {q : ℂ × I → S.pt ℂ}
    (L : Near.Vary.Loop p Y.π.pt q)
    (a : ℝ → H.Mark)

def Follows (F : ℝ → n → ℂ) (f : ℝ → ℂ) : Prop :=
  ∀ᶠ ε in 𝓕, ∃ g : ε ∈ Ico 0 L.r,
    ∃ (x : X.pt (H.seat (H.loc (a ε)))) (γ : Path x x),
      (∀ i, c.hom.pt (γ i).val = L.f ((⟨ε,g⟩,1),i)) ∧
      f ε = loopValue γ (singleB _ ℂ 1 X (M.readC (a ε) (F ε)))
end AntiMarking

namespace Near.Vary
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X,ℂ)} {d : C(X,X)}
    {base : X → B} {q : ℂ × I → B} {N : Set X}
    {K : LoopKit p base q d N} {U V : Set X} {L : Loop p base q}
    {Z : ℝ → Type} [∀ ε, TopologicalSpace (Z ε)]
    {j : ∀ ε, Z ε → X} {c b : ∀ ε, (cochain ℂ (Z ε)).E 1}
    {u v w f : Strip X} {A B₀ C₀ D : ℝ → ℂ}

lemma ChartPart.center (hf : ChartPart K U f) (hd : MapsTo d U U) (t : I) :
    f (0,1) t ∈ U := by
  induction hf generalizing t with
  | regular h hx ha hb ea eb inside => exact inside t
  | half h hr small inside => exact inside t
  | @circle x T R h pos inside =>
    have e (a : ℝ) : Neck.mid 0 a = 0 := norm_eq_zero.mp (by rw [Neck.mid_norm,abs_zero])
    simp only [circlePart,e,T.center]
    exact inside
  | reverse h ih => exact ih _
  | deck h ih => exact hd (ih _)
  | join hu hv h iu iv =>
    unfold splice
    split
    · exact iu _
    · exact iv _

lemma Loop.cont_at (eq : ∀ e i, L.f (e,i) = f (e.1.val,e.2) i) (i : I) :
    Tendsto (fun ε : ℝ => f (ε,1) i) 𝓕 (𝓝 (f (0,1) i)) := by
  have h : ContinuousWithinAt (fun ε : ℝ => f (ε,1) i) (Ico 0 L.r) 0 := by
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ (show (0:ℝ) ∈ Ico 0 L.r from ⟨le_rfl,L.pos⟩)]
    apply Continuous.continuousAt
    exact (L.f.continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const :
      Continuous (fun x : Ico 0 L.r => ((x,(1:I)),i)))).congr fun x => eq _ _
  exact h.tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT L.pos) Ioo_subset_Ico_self))

lemma Loop.entry_exit (eq : ∀ e i, L.f (e,i) = splice u (splice v w) (e.1.val,e.2) i)
    (uv : Meets u v) :
    Tendsto (fun ε : ℝ => v (ε,1) 0) 𝓕 (𝓝 (v (0,1) 0)) ∧
    Tendsto (fun ε : ℝ => v (ε,1) 1) 𝓕 (𝓝 (v (0,1) 1)) := by
  have first (ε : ℝ) :
      splice u (splice v w) (ε,1) ⟨1/2,by constructor <;> norm_num⟩ = u (ε,1) 1 := by
    unfold splice
    rw [dif_pos (show (1:ℝ)/2 ≤ 1/2 from le_rfl)]
    exact congrArg (u (ε,1)) (Subtype.ext (by norm_num))
  have last (ε : ℝ) :
      splice u (splice v w) (ε,1) ⟨3/4,by constructor <;> norm_num⟩ = v (ε,1) 1 := by
    unfold splice
    rw [dif_neg (show ¬(3:ℝ)/4 ≤ 1/2 by norm_num),dif_pos (show 2 * ((3:ℝ)/4) - 1 ≤ 1/2 by norm_num)]
    exact congrArg (v (ε,1)) (Subtype.ext (by norm_num))
  constructor
  · have r := Loop.cont_at eq ⟨1/2,by constructor <;> norm_num⟩
    simp only [first] at r
    rw [← uv.self_of_nhdsWithin (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl) 1]
    exact r.congr' ((Filter.Eventually.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self) uv).mono fun _ e => e 1)
  · have r := Loop.cont_at eq ⟨3/4,by constructor <;> norm_num⟩
    simpa only [last] using r

def Jump (Z : ℝ → Type) [∀ ε, TopologicalSpace (Z ε)]
    (j : ∀ ε, Z ε → X) (c b : ∀ ε, (cochain ℂ (Z ε)).E 1)
    (v : Strip X) (D : ℝ → ℂ) : Prop :=
  ∀ᶠ ε in 𝓕, ∀ {x y : Z ε} (p : Path x y),
    (∀ i, j ε (p i) = v (ε,1) i) → pathEval p (c ε) - pathEval p (b ε) = D ε

lemma Meets.edge (h : Meets u v) : ∀ᶠ ε in 𝓕, u (ε,1) 1 = v (ε,1) 0 :=
  (Filter.Eventually.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self) h).mono fun _ e => e 1

lemma Tracks.cross (hu : Tracks Z j c u A) (hv : Tracks Z j b v B₀)
    (hw : Tracks Z j c w C₀) (uv : Meets u v) (vw : Meets v w)
    (cy : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε))
    (jump : Jump Z j c b v D) :
    Tracks Z j c (splice u (splice v w)) (fun ε => A ε + (B₀ ε + D ε + C₀ ε)) := by
  filter_upwards [hu,hv,hw,uv.edge,vw.edge,cy,jump] with ε a h k e g r s x y γ he
  have e' : u (ε,1) 1 = splice v w (ε,1) 0 := by rw [splice_left,e]
  obtain ⟨z,l,m,rfl,al,am⟩ := split_path (j := j ε) γ e' he
  obtain ⟨t,n,o,rfl,an,ao⟩ := split_path (j := j ε) m g am
  have hn : pathEval n (c ε) = B₀ ε + D ε := by
    rw [← h n an,← s n an]
    abel
  rw [pathEval_trans r,pathEval_trans r,a l al,hn,k o ao]

theorem HasLimit.cross {a a' a'' δ : ℂ} (hu : HasLimit Z j c u a)
    (hv : HasLimit Z j b v a') (hw : HasLimit Z j c w a'')
    (uv : Meets u v) (vw : Meets v w)
    (cy : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε))
    (jump : Jump Z j c b v D) (lim : Tendsto D 𝓕 (𝓝 δ)) :
    HasLimit Z j c (splice u (splice v w)) (a + (a' + δ + a'')) := by
  obtain ⟨_,la,ta⟩ := hu
  obtain ⟨_,lb,tb⟩ := hv
  obtain ⟨_,lc,tc⟩ := hw
  exact ⟨_,la.add ((lb.add lim).add lc),ta.cross tb tc uv vw cy jump⟩

theorem HasSlow.cross (hu : HasSlow Z j c u)
    (hv : HasSlow Z j b v) (hw : HasSlow Z j c w)
    (uv : Meets u v) (vw : Meets v w)
    (cy : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε))
    (jump : Jump Z j c b v D) (lim : Neck.Slow D) :
    HasSlow Z j c (splice u (splice v w)) := by
  obtain ⟨_,la,ta⟩ := hu
  obtain ⟨_,lb,tb⟩ := hv
  obtain ⟨_,lc,tc⟩ := hw
  exact ⟨_,la.add ((lb.add lim).add lc),ta.cross tb tc uv vw cy jump⟩

variable {h : ℝ → ℂ} {z : ∀ ε, cohom ℂ (Z ε) 1}

def Reading (j : ∀ ε, Z ε → X) (z : ∀ ε, cohom ℂ (Z ε) 1)
    (L : Loop p base q) (h : ℝ → ℂ) : Prop :=
  ∀ᶠ ε in 𝓕, ∃ g : ε ∈ Ico 0 L.r, ∃ (x : Z ε) (γ : Path x x),
    (∀ i, j ε (γ i) = L.f ((⟨ε,g⟩,1),i)) ∧ h ε = loopValue γ (z ε)

lemma Reading.value (read : Reading j z L h)
    (eq : ∀ e i, L.f (e,i) = f (e.1.val,e.2) i)
    (cy : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε) ∧ (cochain ℂ (Z ε)).cl (c ε) = z ε)
    (tracked : Tracks Z j c f A) : h =ᶠ[𝓕] A := by
  filter_upwards [read,cy,tracked] with ε he hf hg
  obtain ⟨g,x,γ,e,r⟩ := he
  rw [r,← hf.2,loopValue_cl _ hf.1]
  exact hg γ fun i => (e i).trans (eq _ i)

theorem Loop.Located.slow (hl : L.Located K U V) (read : Reading j z L h)
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε) ∧ (cochain ℂ (Z ε)).cl (c ε) = z ε)
    (hb : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (b ε) ∧ (cochain ℂ (Z ε)).cl (b ε) = z ε)
    (left : ∀ f, ChartPart K U f → HasSlow Z j c f)
    (right : ∀ f, ChartPart K V f → HasSlow Z j b f)
    (cross : ∀ u v w, ChartPart K U u → ChartPart K V v → ChartPart K U w →
      Meets u v → Meets v w →
      (∀ e i, L.f (e,i) = splice u (splice v w) (e.1.val,e.2) i) → ∃ D, Jump Z j c b v D ∧ Neck.Slow D) : Neck.Slow h := by
  obtain ⟨g,sp,e⟩ := hl
  rcases sp with s|s|⟨u,v,w,a,r,k,uv,vw,rfl⟩
  · obtain ⟨_,m,t⟩ := left _ s
    exact m.congr (read.value e hc t).symm
  · obtain ⟨_,m,t⟩ := right _ s
    exact m.congr (read.value e hb t).symm
  · obtain ⟨D,s,l⟩ := cross _ _ _ a r k uv vw e
    obtain ⟨_,m,t⟩ := (left _ a).cross (right _ r) (left _ k) uv vw
      (hc.mono fun _ i => i.1) s l
    exact m.congr (read.value e hc t).symm

def Loop.deckLoop (L : Loop p base q) (d : C(X,X)) (hd : ∀ x, p (d x) = p x)
    (hb : ∀ x, base (d x) = base x) : Loop p base q where
  r := L.r
  pos := L.pos
  f := d.comp L.f
  edge z := congrArg d (L.edge z)
  time z t := (hd _).trans (L.time z t)
  project z t := (hb _).trans (L.project z t)
  fixed i t := congrArg d (L.fixed i t)

lemma Meets.deck_both (m : Meets u v) : Meets (deckStrip d u) (deckStrip d v) :=
  Filter.Eventually.mono m fun _ e i => congrArg d (e i)

lemma deck_splice_path (d : C(X,X)) (u v : Strip X) :
    deckStrip d (splice u v) = splice (deckStrip d u) (deckStrip d v) := by
  funext ε t
  unfold deckStrip splice
  split <;> rfl

lemma Loop.Located.deckLoop (hl : L.Located K U V)
    (hd : ∀ x, p (d x) = p x) (hb : ∀ x, base (d x) = base x) :
    (L.deckLoop d hd hb).Located K U V := by
  obtain ⟨g,sp,e⟩ := hl
  refine ⟨deckStrip d g,?_,fun z t => congrArg d (e z t)⟩
  rcases sp with s|s|⟨u,v,w,a,r,k,uv,vw,rfl⟩
  · exact Or.inl (.deck s)
  · exact Or.inr (Or.inl (.deck s))
  · exact Or.inr (Or.inr ⟨_,_,_,.deck a,.deck r,.deck k,uv.deck_both,vw.deck_both,
      by rw [deck_splice_path,deck_splice_path]⟩)

end Near.Vary
end JSP1045.Prym
#print axioms JSP1045.Prym.Near.Vary.Loop.Located.slow
#print axioms JSP1045.Prym.Near.Vary.HasLimit.cross
end

/-! Reading a Prym period after pullback along the generic coefficient
chart. The two terms are measured on the original and exchanged loops. -/
noncomputable section
set_option maxHeartbeats 195000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT Filter _root_.Topology Set Function
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds.MarkedSystems
open scoped unitInterval
open Near.Vary Geo
local notation "𝓕" => 𝓝[>] (0:ℝ)
namespace AntiMarking

lemma choose_near {P : ℝ → ℂ → Prop}
    (h : ∀ᶠ ε in 𝓕, ∃ x, P ε x) : ∃ f : ℝ → ℂ, ∀ᶠ ε in 𝓕, P ε (f ε) := by
  classical
  let f : ℝ → ℂ := fun ε => if e : ∃ x, P ε x then e.choose else 0
  refine ⟨f,?_⟩
  filter_upwards [h] with ε e
  simpa only [f,dif_pos e] using e.choose_spec

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : SchFT H.A} {j : X ⟶ X} {R : ArithmeticSystem 2 H n}
    {M : AntiMarking X j R}
    {S : Scheme.{0}} {Y : SFT S} {e : Sp H.A ⟶ S} {c : Cart e X Y}
    {p : C(Y.X.pt ℂ,ℂ)} {q : ℂ × I → S.pt ℂ}
    {L : Loop p Y.π.pt q} {a : ℝ → H.Mark}
    {A : Type} [CommRing A] {W : SchFT A} {base : H.A →+* A}
    (b : Cart (Sp.map base) W X)
    {F : ℝ → n → ℂ} {f : ℝ → ℂ}

lemma Follows.pull (h : M.Follows c L a F f) (t : ℝ → A →+* ℂ)
    (along : ∀ᶠ ε in 𝓕, (t ε).comp base = H.eval (a ε))
    {z : ∀ ε, cohom ℂ (W.pt (Sp.pt (t ε))) 1}
    (read : ∀ᶠ ε in 𝓕, ∀ ht : (t ε).comp base = H.eval (a ε),
      singleB _ ℂ 1 W ((Cell.Along.singleCart b).pullB ℂ 1 (hol_pt_comp ht)
        (M.readC (a ε) (F ε))) = z ε) :
    Reading (Z := fun ε => W.pt (Sp.pt (t ε)))
      (fun _ x => c.hom.pt (b.hom.pt x.val)) z L f := by
  filter_upwards [h,along,read] with ε e ht k
  obtain ⟨g,x,γ,eq,val⟩ := e
  let E := b.ptHomeo (hol_pt_comp ht)
  let r := γ.map E.symm.continuous
  have same (i) : b.an (hol_pt_comp ht) (r i) = γ i := E.apply_symm_apply _
  refine ⟨g,_,r,fun i => ?_,?_⟩
  · exact (congrArg (fun u : X.pt (H.seat (H.loc (a ε))) => c.hom.pt u.val) (same i)).trans (eq i)
  erw [val,← k ht,Along.singleB_pullB_cart ℂ 1 (hol_pt_comp ht) b,pullH_apply,loopValue_pull]
  exact (DFunLike.congr_fun (loopValue_congr (A := ℂ) (p := r.map E.continuous)
    (q := γ) same) _).symm

variable (d : C(Y.X.pt ℂ,Y.X.pt ℂ)) (hd : ∀ x, p (d x) = p x)
    (hb : ∀ x, Y.π.pt (d x) = Y.π.pt x)
    (δ : W ⟶ W) (t : ℝ → A →+* ℂ)
    (z : (single W).HN 1)

theorem Follows.anti (h : M.Follows c L a F f)
    (along : ∀ᶠ ε in 𝓕, (t ε).comp base = H.eval (a ε))
    (deck : ∀ x : W.X.pt ℂ,
      c.hom.pt (b.hom.pt (δ.hom.pt x)) = d (c.hom.pt (b.hom.pt x)))
    (read : ∀ᶠ ε in 𝓕, ∀ ht : (t ε).comp base = H.eval (a ε),
      (Cell.Along.singleCart b).pullB ℂ 1 (hol_pt_comp ht) (M.readC (a ε) (F ε)) =
        (single W).periodN (t ε) 1 z -
          pullB (Sp.pt (t ε)) ℂ 1 (singleMap δ) ((single W).periodN (t ε) 1 z)) :
    ∃ v w : ℝ → ℂ,
      Reading (Z := fun ε => W.pt (Sp.pt (t ε)))
        (fun _ x => c.hom.pt (b.hom.pt x.val)) (fun ε => rawN W (t ε) 1 z) L v ∧
      Reading (Z := fun ε => W.pt (Sp.pt (t ε)))
        (fun _ x => c.hom.pt (b.hom.pt x.val)) (fun ε => rawN W (t ε) 1 z)
        (L.deckLoop d hd hb) w ∧ ∀ᶠ ε in 𝓕, f ε = v ε - w ε := by
  let Z := fun ε => W.pt (Sp.pt (t ε))
  let j' : ∀ ε, Z ε → Y.X.pt ℂ := fun _ x => c.hom.pt (b.hom.pt x.val)
  let r := fun ε => rawN W (t ε) 1 z
  let k := fun ε => δ.an (Sp.pt (t ε))
  have tr : Reading j' (fun ε => r ε - pullH ℂ (k ε) 1 (r ε)) L f := by
    apply Follows.pull b h t along
    filter_upwards [read] with ε eq ht
    rw [eq ht,map_sub,singleB_pullB]
    all_goals rfl
  let test (ε : ℝ) (u : ℂ) :=
    ∃ g : ε ∈ Ico 0 L.r, ∃ (x : Z ε) (γ : Path x x),
      (∀ i, j' ε (γ i) = L.f ((⟨ε,g⟩,1),i)) ∧
      u = loopValue γ (r ε) ∧ f ε = u - loopValue (γ.map (k ε).continuous) (r ε)
  have pick : ∀ᶠ ε in 𝓕, ∃ u, test ε u := by
    filter_upwards [tr] with ε e
    obtain ⟨g,x,γ,eq,m⟩ := e
    refine ⟨_,g,x,γ,eq,rfl,?_⟩
    rw [m,map_sub,pullH_apply,loopValue_pull]
  obtain ⟨v,hv⟩ := choose_near pick
  refine ⟨v,fun ε => v ε - f ε,?_,?_,Eventually.of_forall fun ε => (sub_sub_cancel (v ε) (f ε)).symm⟩
  · filter_upwards [hv] with ε e
    obtain ⟨g,x,γ,eq,m,_⟩ := e
    exact ⟨g,x,γ,eq,m⟩
  filter_upwards [hv] with ε e
  obtain ⟨g,x,γ,eq,m,s⟩ := e
  refine ⟨g,_,γ.map (k ε).continuous,fun i => ?_,?_⟩
  · exact (deck (γ i).val).trans (congrArg d (eq i))
  rw [s,sub_sub_cancel]

end AntiMarking
end JSP1045.Prym
#print axioms JSP1045.Prym.AntiMarking.Follows.anti
end
