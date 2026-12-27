import JSP1045.PrymOpenReady
import JSP1045.PrymLoopLanding

/-! Track the homotopy already on the open normalization. In particular
a turn about a deleted node remains visible. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set Metric
open OAI.NumberTheory.Transcendence Betti Curves Analytic
open Path.Homotopic.Quotient
open scoped unitInterval

variable {X B Y Z : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : C(X,ℂ)} {d : C(X,X)} {base : X → B} {q : ℂ × I → B}
    {N U V : Set X} {K : LoopKit p base q d N} {x y z : Y}
    {φ : C(Y,Center p base q)} {ψ : C(Z,Center p base q)}

def Stamp (K : LoopKit p base q d N) (U : Set X) (φ : C(Y,Center p base q))
    (a : MovingSection p base q (φ x).val) (b : MovingSection p base q (φ y).val)
    (u : πpath x y) : Prop :=
  ∃ (f : Strip X) (γ : Path x y),
    ChartPart K U f ∧ Fits f a b (γ.map φ.continuous) ∧ mk γ = u

variable {a : MovingSection p base q (φ x).val} {b : MovingSection p base q (φ y).val}
    {c : MovingSection p base q (φ z).val}

lemma Stamp.trans {u : πpath x y} {v : πpath y z}
    (h : Stamp K U φ a b u) (j : Stamp K U φ b c v) : Stamp K U φ a c (u.trans v) := by
  obtain ⟨f,γ,hf,ff,rfl⟩ := h
  obtain ⟨g,δ,hg,gg,rfl⟩ := j
  refine ⟨_,γ.trans δ,hf.join hg (ff.meets gg),?_,rfl⟩
  rw [Path.map_trans]
  exact ff.splice_fit gg

lemma Stamp.symm {u : πpath x y} (h : Stamp K U φ a b u) : Stamp K U φ b a u.symm := by
  obtain ⟨f,γ,hf,ff,rfl⟩ := h
  exact ⟨_,γ.symm,hf.reverse,ff.reverse,rfl⟩

theorem local_stamp (emb : IsEmbedding (fun y => (φ y).val))
    {w : X} {T : StripChart p base q w} {H R : ℝ}
    (ord : K.ordinary w T H) (le : R ≤ H) (good : T.Works R U)
    (in_sheet : ∀ z : ℂ × ℂ, ‖z‖ < R → z.2 = 0 →
      T.lift 0 z ∈ range (fun y => (φ y).val))
    (γ : Path x y) (h : ∀ i, (φ (γ i)).val ∈ T.chartRegion R)
    (a : MovingSection p base q (φ x).val) (b : MovingSection p base q (φ y).val) :
    Stamp K U φ a b (mk γ) := by
  have hy (i) := StripChart.central_valid good (x := φ (γ i)) (h i)
  have ax := hy 0
  have ay := hy 1
  have hx := h 0
  have hz := h 1
  rw [γ.source] at ax hx
  rw [γ.target] at ay hz
  obtain ⟨δ,⟨f,hf,fit⟩,de⟩ := StripChart.line good ord le a b hx hz
  have pos := (norm_nonneg _).trans_lt ax.2.1
  let D := ball (0:ℂ) R
  have : ContractibleSpace D := (convex_ball _ _).contractibleSpace ⟨0,mem_ball_self pos⟩
  let v (z : D) := (z.val,(0:ℂ))
  have bd (z : D) : ‖v z‖ < R := by
    unfold v
    rw [Prod.norm_mk,norm_zero]
    exact max_lt (mem_ball_zero_iff.mp z.prop) pos
  choose g hg using fun z : D => in_sheet (v z) (bd z) rfl
  have G (z : D) : (φ (g z)).val = T.lift 0 (v z) := hg z
  have cg : Continuous g := by
    apply emb.continuous_iff.mpr
    change Continuous (fun z => (φ (g z)).val)
    simp_rw [G]
    exact continuous_iff_continuousAt.mpr fun z => (good _ (bd z) 0).1.comp
      (f := fun i : D => (v i,0)) (by unfold v;fun_prop)
  let a₀ : D := ⟨(T.inv (φ x).val).1,mem_ball_zero_iff.mpr ax.2.1⟩
  let a₁ : D := ⟨(T.inv (φ y).val).1,mem_ball_zero_iff.mpr ay.2.1⟩
  let α : Path a₀ a₁ := ⟨⟨fun i => ⟨seg a₀.val a₁.val i,
    mem_ball_zero_iff.mpr (seg_bound ax.2.1 ay.2.1 i)⟩,by unfold seg;fun_prop⟩,
    Subtype.ext (seg_zero _ _),Subtype.ext (seg_one _ _)⟩
  have co : Continuous (fun i => T.inv (φ (γ i)).val) :=
    continuous_iff_continuousAt.mpr fun i => (hy i).1.comp
      (f := fun s => (φ (γ s)).val) (by fun_prop)
  let β : Path a₀ a₁ := ⟨⟨fun i => ⟨(T.inv (φ (γ i)).val).1,
    mem_ball_zero_iff.mpr (hy i).2.1⟩,co.fst.subtype_mk _⟩,
    Subtype.ext (by change (T.inv (φ (γ 0)).val).1 = _;rw [γ.source]),
    Subtype.ext (by change (T.inv (φ (γ 1)).val).1 = _;rw [γ.target])⟩
  have sx : x = g a₀ := emb.injective (ax.2.2.symm.trans (G a₀).symm)
  have sy : y = g a₁ := emb.injective (ay.2.2.symm.trans (G a₁).symm)
  have eq₁ : ((α.map cg).cast sx sy).map φ.continuous = δ := by
    ext i
    exact (G (α i)).trans (de i).symm
  have eq₂ : (β.map cg).cast sx sy = γ := by
    ext i
    exact emb.injective ((G (β i)).trans (hy i).2.2)
  refine ⟨f,(α.map cg).cast sx sy,hf,eq₁.symm ▸ fit,?_⟩
  rw [← eq₂,mk_cast,mk_cast]
  exact congrArg (fun v : πpath a₀ a₁ => (v.map (⟨g,cg⟩ : C(D,Y))).cast sx sy)
    (show mk α = mk β from Subsingleton.elim _ _)

theorem in_sheet (j : Sheets p base q d N ψ)
    (e : C(Y,Z)) (emb : IsEmbedding e) (o : IsOpen U)
    (runs : ∀ i, (ψ i).val ∈ U ↔ i ∈ range e)
    {W : Type} [TopologicalSpace W] (k : C(W,Y))
    (out : ∀ i, (ψ (e (k i))).val ∉ N)
    (free : ∀ i, d (ψ (e (k i))).val ≠ (ψ (e (k i))).val)
    (K : LoopKit p base q d N) :
    ∀ x y (u : πpath x y)
      (a : MovingSection p base q (ψ (e (k x))).val)
      (b : MovingSection p base q (ψ (e (k y))).val),
      Stamp K U (ψ.comp e) a b (u.map k) := by
  apply path_induction
  · rintro i l m ⟨γ⟩ ⟨δ⟩ h r a b
    let mid := Classical.choice (K.has_section (ψ (e (k l))) (out l))
    have t := (h a mid).trans (r mid b)
    change Stamp K U (ψ.comp e) a b (mk ((γ.trans δ).map k.continuous))
    rw [Path.map_trans]
    exact t
  intro z
  let y := ψ (e (k z))
  obtain ⟨T,H,pos,ord⟩ := K.smooth _ y.prop.1 y.prop.2 (out z)
  let A := range (fun i => (ψ i).val)
  have u : y.val ∈ U := (runs _).mpr (mem_range_self _)
  have no : d y.val ∉ A := by
    rintro ⟨i,hi⟩
    exact free z (j.share _ i hi.symm)
  obtain ⟨r,hr,box⟩ := Metric.mem_nhds_iff.mp (T.box j.fixed o u)
  have openA := j.closed.isClosed_range.isOpen_compl.preimage d.continuous
  obtain ⟨v,hv,away⟩ := Metric.mem_nhds_iff.mp (T.box j.fixed openA no)
  let R := min H (min r v)
  have g : T.Works R U := fun t ht => box (mem_ball_zero_iff.mpr ((lt_min_iff.mp ht).2 |> lt_min_iff.mp).1)
  let f (i) := (ψ (e (k i))).val
  have reg := T.region_mem (lt_min pos (lt_min hr hv))
  refine ⟨f ⁻¹' T.chartRegion R,(show Continuous f by unfold f;fun_prop).continuousAt.preimage_mem_nhds reg,?_⟩
  intro i l γ h a b
  refine local_stamp (φ := ψ.comp e) (j.closed.isEmbedding.comp emb) ord (min_le_left ..) g ?_
    (γ.map k.continuous) (fun i => h (mem_range_self i)) a b
  intro t ht zero
  have q := g t ht 0
  have a' := away (mem_ball_zero_iff.mpr ((lt_min_iff.mp ht).2 |> lt_min_iff.mp).2) 0
  obtain ⟨w,hw⟩ := (j.cover _ (q.2.1.trans zero) (by rw [q.2.2.1,zero])).resolve_right a'.2.2.2.1
  change (ψ w).val = T.lift 0 t at hw
  obtain ⟨i,rfl⟩ := (runs w).mp (by rw [hw]; exact q.2.2.2.1)
  exact ⟨i,hw⟩

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.in_sheet

namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set Metric
open OAI.NumberTheory.Transcendence Betti Curves Analytic
open Path.Homotopic.Quotient
open scoped unitInterval

variable {X B Y Z : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : C(X,ℂ)} {d : C(X,X)} {base : X → B} {q : ℂ × I → B}
    {N U V : Set X} {K : LoopKit p base q d N} {x y z : Y}
    {ψ : C(Z,Center p base q)} (j : Sheets p base q d N ψ)
    (e : C(Y,Z)) (emb : IsEmbedding e) (o : IsOpen U) (ud : ∀ i ∈ U, d i ∈ U)
    (runs : ∀ i, (ψ i).val ∈ U ↔ i ∈ range e)
local notation "φ" => ψ.comp e

include j emb o ud runs in
lemma stamp_enter (x : Y) (nx : (φ x).val ∈ N) :
    ∃ a, FixedStart d a ∧ ∃ y : Shell φ U N,
      ∃ (b : MovingSection p base q (φ y.val).val) (α : Path x y.val),
        Stamp K U φ a b (mk α) := by
  obtain ⟨a,fa,k,ok,b,γ,_,keep,f,part,fit⟩ :=
    j.enter (K := K) o ud (e x) ((runs _).mpr (mem_range_self _)) nx
  obtain ⟨y,ey⟩ := (runs k).mp ok.1
  subst k
  obtain ⟨α,h⟩ := lift_arc e emb γ.toContinuousMap γ.source γ.target
    (fun i => (runs _).mp (keep i))
  have eq : α.map (φ).continuous = γ.map ψ.continuous := by
    apply Path.ext
    funext i
    exact congrArg ψ (h i)
  exact ⟨a,fa,⟨y,ok⟩,b,α,f,α,part,eq.symm ▸ fit,rfl⟩

include j emb o ud runs in
theorem stamp_route [Plots Y] [CManifold Y]
    (free : ∀ z, d (φ z).val = (φ z).val → (φ z).val ∈ N)
    (large : (Shell φ U N).Nonempty → HolLarge (Shell φ U N))
    (shell : IsOpen (Shell φ U N))
    (nx : (φ x).val ∈ N) (ny : (φ y).val ∈ N) (γ : Path x y) :
    ∃ a b, FixedStart d a ∧ FixedStart d b ∧ Stamp K U φ a b (mk γ) := by
  obtain ⟨a,ha,i,u,α,ta⟩ := stamp_enter (K := K) j e emb o ud runs x nx
  obtain ⟨b,hb,k,v,β,tb⟩ := stamp_enter (K := K) j e emb o ud runs y ny
  obtain ⟨ρ,hρ⟩ := route_in (large ⟨_,i.prop⟩) shell i k (mk α) (mk β) (mk γ)
  have s := in_sheet j e emb o runs (subVal (Shell φ U N)) (fun t => t.prop.2)
    (fun t h => t.prop.2 (free _ h)) K i k ρ u v
  refine ⟨a,b,ha,hb,?_⟩
  rw [← hρ]
  exact (ta.trans s).trans tb.symm

include j in
theorem stamp_loop {a : MovingSection p base q (φ x).val} {b : MovingSection p base q (φ y).val}
    (ha : FixedStart d a) (hb : FixedStart d b)
    (nx : (φ x).val ∈ N) (ny : (φ y).val ∈ N)
    (γ : Path x y) (u : Stamp K U φ a b (mk γ)) :
    ∃ (L : Loop p base q) (β : Path x y), L.Located K U V ∧ mk β = mk γ ∧
      ∀ i, L.central i = ((β.map (φ).continuous).trans
        (returnArc j.flip (Subtype.ext (j.nodes _ nx).symm)
          (Subtype.ext (j.nodes _ ny).symm) (β.map (φ).continuous))) i := by
  obtain ⟨f,β,hf,t,eq⟩ := u
  have hh := t.flip (a' := a) (b' := b) j (Subtype.ext (j.nodes _ nx).symm)
    (Subtype.ext (j.nodes _ ny).symm) ha hb
  have w := t.splice_fit hh
  obtain ⟨L,l⟩ := make_loop w.1 (w.2.1.mono fun ε h i => (h i).2.trans (h i).1.symm)
    (fun i t => (w.2.2 i t).trans (w.2.2 0 t).symm)
  exact ⟨L,β,⟨_,Or.inl (hf.join hf.deck.reverse (t.meets hh)),l⟩,eq,
    fun i => Subtype.ext ((l L.zero i).trans (w.2.2 0 i))⟩

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.stamp_route

end

/-! Lift doubled paths in the original open family. The homotopy
is within that family, so puncture periods are preserved. -/
noncomputable section
set_option maxHeartbeats 460000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central OpenBundle MarkedSmoothing Near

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

open OAI.NumberTheory.Transcendence Analytic

theorem lifting_fibers (F : Family (K := K) M)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) (x : F.a.J.Pt) :
    CManifold (F.Z.bar.pt (F.a.J.seat x)) ∧
    PathConnectedSpace (F.Z.bar.pt (F.a.J.seat x)) ∧
    CompactSpace (F.Z.bar.pt (F.a.J.seat x)) ∧
    CManifold (F.Z.U.pt (F.a.J.seat x)) ∧
    PathConnectedSpace (F.Z.U.pt (F.a.J.seat x)) := by
  have := IsProjective.isProper F.Z.bar.π
  have := HallTile.snc_connected X pc (F.a.proj.pt x)
  let f := F.b.U.ptHomeo (F.a.proj.toHom.seat x)
  exact ⟨inferInstanceAs (CManifold (F.Z.bar.π.An _)),
    HallTile.snc_connected (completed F.Z) (F.completed_conn pc) x,
    inferInstanceAs (CompactSpace (F.Z.bar.π.An _)),
    inferInstanceAs (CManifold (F.Z.U.π.An _)),
    f.symm.surjective.pathConnectedSpace f.symm.continuous⟩

namespace Landing
open Vary Filter _root_.Topology
variable {q₀ : ℂ × unitInterval → (Sp Z.C.Y.A).pt ℂ}
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), q₀ (t,0) = (ax.a.j t).val)

local notation "Φ" => sheet D F.m.transverse.sr (F.targetMap q x) (R.movingCenter center origin)
local notation "N₀" => A.centralNodesSet q₀

local notation "ξ" => F.Z.j.an (F.targetMap q x)
local notation "φ" => ContinuousMap.comp Φ ξ
local notation "θ" => ((R.movingCenter center origin) ∘ (R.j.an (F.targetMap q x)))

lemma open_right (y : F.Z.U.pt (F.targetMap q x)) :
    θ ((right E F.regular).an (F.targetMap q x) y) = φ y := by
  have w : F.Z.j ≫ right D F.m.transverse.sr = right E F.regular ≫ R.j := by
    apply SFT.Hom.ext'
    exact R.co.plus.symm
  exact congrArg (R.movingCenter center origin) (DFunLike.congr_fun (SFT.Hom.anSquare (F.targetMap q x) w) y)

lemma open_left (y : F.Z.U.pt (F.targetMap q x)) :
    (θ ((left E F.regular).an (F.targetMap q x) y)).val = A.totalFlip (φ y).val := by
  have w : F.Z.j ≫ left D F.m.transverse.sr = left E F.regular ≫ R.j := by
    apply SFT.Hom.ext'
    exact R.co.minus.symm
  exact (congrArg (fun z => (R.movingCenter center origin z).val)
    (DFunLike.congr_fun (SFT.Hom.anSquare (F.targetMap q x) w) y)).trans
    (R.moving_deck center origin ((right D F.m.transverse.sr).an _ (ξ y))).symm

lemma open_node (i : (nodes (X := F.Z.U) E F.regular).pt (F.targetMap q x)) :
    (φ ((glue E F.regular).an (F.targetMap q x) i)).val ∈ N₀ := by
  let z := (glue E F.regular).an (F.targetMap q x) i
  apply (A.in_center q₀ (φ z).prop.1 (φ z).prop.2).mpr
  exact (R.open_left center origin z).symm.trans
    ((congrArg (fun v => (θ v).val) (DFunLike.congr_fun
      (SFT.an_comm (F.targetMap q x) (aligned E F.regular)) i)).trans
      (congrArg Subtype.val (R.open_right center origin z)))

theorem window_runs {S : Scheme.{0}} {W W₁ : SFT S}
    {v : S ⟶ Sp F.a.J.A} {s : S.pt ℂ}
    {a : Cart v W F.Z.bar} {b : Cart v W₁ F.Z.U} {i : W₁ ⟶ W}
    (co : b.Comm a i F.Z.j) (h : v.pt s = (F.targetMap q x))
    (r : Z.Z.bar.X ⟶ F.Z.bar.X) (matchBase : k.hom = B.b.hom ≫ r)
    {U : Set (A.curve.X.pt ℂ)}
    (view : ∀ y (z : F.Z.bar.pt (F.targetMap q x)), outer A r y = z.val →
      (y ∈ U ↔ z ∈ window a h (range i.hom))) (z : F.Z.bar.pt (F.targetMap q x)) :
    (Φ z).val ∈ U ↔ z ∈ range ξ := by
  rw [view (Φ z).val z (R.project_right center r matchBase z)]
  have e : z ∈ window a h (range i.hom) ↔ (a.ptHomeo h).symm z ∈ range (i.an s) :=
    (i.ac_mem_range _).symm
  rw [e]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨b.an h y,((DFunLike.congr_fun (co.an h) y).symm.trans
      ((congrArg (a.ptHomeo h) hy).trans ((a.ptHomeo h).apply_symm_apply z)))⟩
  rintro ⟨y,rfl⟩
  obtain ⟨w,rfl⟩ := (b.ptHomeo h).surjective y
  exact ⟨w,(a.ptHomeo h).injective ((DFunLike.congr_fun (co.an h) w).trans
    ((a.ptHomeo h).apply_symm_apply _).symm)⟩

section Choose
open TopologicalSpace
variable {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    {𝕜 : Type} [Field 𝕜] {P : SNC 𝕜}
    {v : Sp 𝕜 ⟶ Sp F.a.J.A} {w : (Sp 𝕜).pt ℂ}
    {σ₀ : Sp 𝕜 ⟶ Sp Z.B.A}

theorem choose_windows
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (U : R.face.Probe E₀ f₀ x)
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), q₀ (t,0) = (U.full.axis.a.j t).val)
    (mot : Vary.Motion (Near.time Z.C) q₀ U.full.axis.y.val)
    (r : Z.Z.bar.X ⟶ F.Z.bar.X) (matchBase : k.hom = B.b.hom ≫ r)
    (a' : Cart v P.bar F.Z.bar) (h : v.pt w = (F.targetMap q x))
    (V : TopologicalSpace.Opens P.bar.X) (cover : (Set.range P.j.hom)ᶜ ⊆ V)
    (a : Cart σ₀ P.bar Z.Z.bar) (ha : a'.hom = a.hom ≫ r)
    (b : Cart v P.U F.Z.U) (co : b.Comm a' P.j F.Z.j) :
    let φ₀ := sheet D F.m.transverse.sr (F.targetMap q x) (R.movingCenter U.full.center origin)
    ∃ V₁ V₂ : Set (A.curve.X.pt ℂ),
      Patch φ₀ A.totalFlip N₀ V₁ ∧ Patch φ₀ A.totalFlip N₀ V₂ ∧ N₀ ⊆ V₁ ∪ V₂ ∧
      (∀ i, (φ₀ i).val ∈ V₁ ↔ i ∈ Set.range (F.Z.j.an (F.targetMap q x))) ∧
      ∀ y (u : P.bar.pt w), (A.D.p ≫ A.q).pt y = a.hom.pt u.val →
        (y ∈ V₁ ↔ u.val.support ∈ Set.range P.j.hom) ∧ (y ∈ V₂ ↔ u.val.support ∈ V) := by
  have z := F.lifting_fibers pc (q.pt x)
  have : CManifold (F.Z.bar.pt (F.targetMap q x)) := z.1
  have : PathConnectedSpace (F.Z.bar.pt (F.targetMap q x)) := z.2.1
  have : CompactSpace (F.Z.bar.pt (F.targetMap q x)) := z.2.2.1
  have mv : Vary.Motion (Near.time Z.C) q₀ (q₀ (0,0)) := (mot.center 0).symm ▸ mot
  obtain ⟨V₁,V₂,p₁,p₂,all,view,coeff⟩ := R.window_tests U.full.center origin r matchBase a' h
    (Set.range P.j.hom) mv V P.j.hom.isOpenEmbedding.isOpen_range V.isOpen
    (fun t => (Classical.em (t ∈ Set.range P.j.hom)).imp_right fun z => cover z) a ha
  exact ⟨V₁,V₂,p₁,p₂,all,R.window_runs U.full.center origin co h r matchBase
    (fun y z e => (view y z e).1),coeff⟩

end Choose

variable [CManifold (F.Z.U.pt (F.targetMap q x))] [PathConnectedSpace (F.Z.U.pt (F.targetMap q x))]
    {U : Set (A.curve.X.pt ℂ)}
    (runs : ∀ i, (sheet D F.m.transverse.sr (F.targetMap q x)
      (R.movingCenter center origin) i).val ∈ U ↔ i ∈ Set.range (F.Z.j.an (F.targetMap q x)))

include runs in
lemma open_shell :
    IsOpen (Shell φ U N₀) ∧ ((Shell φ U N₀).Nonempty → HolLarge (Shell φ U N₀)) := by
  let f (i : F.Z.U.pt (F.targetMap q x)) := (ξ i).val
  let W := F.Z.bar.X.unitOpen F.m.s
  have eq : Shell φ U N₀ = {i | (f i).support ∈ W} := by
    ext i
    change ((Φ (ξ i)).val ∈ U ∧ (Φ (ξ i)).val ∉ N₀) ↔ _
    rw [R.sheet_smooth center origin,runs,and_iff_right (mem_range_self _)]
    rfl
  rw [eq]
  have h (i : F.Z.U.pt (F.targetMap q x)) : HolAt f i :=
    (F.Z.j.hom.regAt_pt i.val).comp regAt_subtype_val
  exact ⟨W.isOpen.preimage (pt.continuous_support.comp
    (continuous_iff_continuousAt.mpr fun i => (h i).continuousAt)),
    fun ne => HolLarge.scheme_preimage h W.isOpen (pt.dense_hol_preimage h W.isOpen ne)⟩

open Path.Homotopic.Quotient

include runs in
theorem lift_retained [CompactSpace (F.Z.bar.pt (F.targetMap q x))]
    (move : Vary.Motion (Near.time Z.C) q₀ (q₀ (0,0)))
    (kit : Vary.LoopKit A.totalTime A.curve.π.pt q₀ A.totalFlip N₀)
    (ou : IsOpen U) (stable : ∀ z ∈ U, A.totalFlip z ∈ U)
    (i : TestIndex E F.regular (F.targetMap q x)) :
    ∃ L : Vary.Loop A.totalTime A.curve.π.pt q₀, L.Located kit U U ∧
      ∃ f : C(unitInterval × unitInterval,(F.openTotal E).pt (F.targetMap q x)),
      (∀ t, θ (f (0,t)) = L.central t) ∧
      (∀ t, f (1,t) = across E F.regular (F.targetMap q x) i.2.2 t) ∧
      ∀ t, f (t,0) = f (t,1) := by
  let j := R.sheets center origin move
  obtain ⟨op,large⟩ := R.open_shell center origin runs
  have free (z) : A.totalFlip (φ z).val = (φ z).val → (φ z).val ∈ N₀ :=
    (A.in_center q₀ (φ z).prop.1 (φ z).prop.2).mpr
  have nx := R.open_node center origin i.1
  have ny := R.open_node center origin i.2.1
  obtain ⟨a,b,ha,hb,w⟩ := stamp_route (K := kit) j ξ
    (F.Z.j.hom.isOpenEmbedding_an F.Z.j.over).isEmbedding ou stable runs free large op nx ny i.2.2
  obtain ⟨L,β,hl,hβ,pt⟩ := stamp_loop (V := U) j ξ ha hb nx ny i.2.2 w
  have same : Path.Homotopic.Quotient.mk (across E F.regular (F.targetMap q x) β) = Path.Homotopic.Quotient.mk (across E F.regular (F.targetMap q x) i.2.2) := by
    simp only [across,outPath,mk_trans,mk_cast,mk_map,mk_symm,hβ]
  obtain ⟨g⟩ := Path.Homotopic.Quotient.eq.mp same
  refine ⟨L,hl,⟨_,g.continuous⟩,?_,fun t => g.map_one_left t,
    fun t => (g.source t).trans (g.target t).symm⟩
  intro t
  refine (congrArg θ (g.map_zero_left t)).trans ?_
  have app {u v : (F.openTotal E).pt (F.targetMap q x)} (γ : Path u v) : γ.toContinuousMap t = γ t := rfl
  rw [app,pt,across,Path.trans_apply,Path.trans_apply]
  split
  · exact R.open_right center origin _
  · exact Subtype.ext (R.open_left center origin _)

end Landing
end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.lift_retained
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.choose_windows
