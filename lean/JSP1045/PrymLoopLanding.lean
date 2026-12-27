import JSP1045.PrymFilJoin
import JSP1045.PrymLoopAcross
import JSP1045.PrymLoopWindow
import JSP1045.PrymFilHomotopy

/-! Identify the two components of the moving center with the
normalization of the actual complete split fiber, with the given
Cartesian pullback on the coefficient curve. -/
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

namespace Landing
open OAI.NumberTheory.Transcendence Analytic
open Vary Filter _root_.Topology
variable {q₀ : ℂ × unitInterval → (Sp Z.C.Y.A).pt ℂ}
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), q₀ (t,0) = (ax.a.j t).val)

def movingCenter
    (center : ax.y.val = Z.C.Y.H.seat (o.pt x))
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), q₀ (t,0) = (ax.a.j t).val) :
    (F.fullTotal D).pt (F.targetMap q x) ≃ₜ Center A.totalTime A.curve.π.pt q₀ :=
  (R.full center).trans (A.frozenView ax.a origin (fun _ => rfl))

local notation "target" => F.targetMap q x
local notation "Φ" => sheet D F.m.transverse.sr (F.targetMap q x) (R.movingCenter center origin)
local notation "N₀" => A.centralNodesSet q₀

lemma moving_deck (z : (F.fullTotal D).pt (F.targetMap q x)) :
    A.totalFlip (R.movingCenter center origin z).val =
      (R.movingCenter center origin ((F.fullDeck D).an _ z)).val := by
  rw [movingCenter,Homeomorph.trans_apply,Homeomorph.trans_apply,R.full_deck center]
  rfl

lemma sheet_node (i : (nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x)) :
    (Φ ((glue D F.m.transverse.sr).an _ i)).val ∈ N₀ := by
  let y := (glue D F.m.transverse.sr).an _ i
  apply (A.in_center q₀ (Φ y).prop.1 (Φ y).prop.2).mpr
  exact (R.moving_deck center origin ((right D F.m.transverse.sr).an _ y)).trans
    (congrArg (fun z => (R.movingCenter center origin z).val)
      (DFunLike.congr_fun (SFT.an_comm (F.targetMap q x) (aligned D F.m.transverse.sr)) i))

lemma sheet_smooth (z : F.Z.bar.pt (F.targetMap q x)) :
    (Φ z).val ∉ N₀ ↔ z.val.support ∈ F.Z.bar.X.unitOpen F.m.s := by
  let y := (right D F.m.transverse.sr).an (F.targetMap q x) z
  have e : A.totalFlip (Φ z).val = (Φ z).val ↔ (F.fullDeck D).hom.pt y.val = y.val := by
    change A.totalFlip (R.movingCenter center origin y).val =
      (R.movingCenter center origin y).val ↔ _
    rw [R.moving_deck center origin]
    exact ⟨fun h => congrArg Subtype.val ((R.movingCenter center origin).injective
      (Subtype.ext h)),fun h => congrArg (fun v => (R.movingCenter center origin v).val)
      (Subtype.ext h)⟩
  have p : D.p y.val.support = z.val.support := by
    have eq : D.p.pt y.val = z.val := by
      change D.p.pt ((top D F.m.transverse.sr).pt z.val) = _
      rw [← pt.pt_comp,top_p,pt.pt_id]
    exact congrArg pt.support eq
  rw [A.in_center q₀ (Φ z).prop.1 (Φ z).prop.2,e,F.full_fixed D,p,not_not,
    F.m.transverse.sr.mem_unitOpen]

lemma sheets [CompactSpace (F.Z.bar.pt (F.targetMap q x))]
    (a : Vary.Motion (Near.time Z.C) q₀ (q₀ (0,0))) :
    Sheets A.totalTime A.curve.π.pt q₀ A.totalFlip N₀ Φ := by
  letI := A.separated
  exact two_sheets D F.m.transverse.sr (F.targetMap q x) (R.movingCenter center origin)
    (R.moving_deck center origin) a.center
    (fun z => congrArg (Near.time Z.C) (A.same_base z)) A.same_base A.flip_inv
    (fun _ h => A.fixed_node (A.zero_on_nodes a h) h.2)

variable [CManifold (F.Z.bar.pt (F.targetMap q x))] [PathConnectedSpace (F.Z.bar.pt (F.targetMap q x))]
    (r : Z.Z.bar.X ⟶ F.Z.bar.X) (matchBase : k.hom = B.b.hom ≫ r)
    {S : Scheme.{0}} {W : SFT S} {v : S ⟶ Sp F.a.J.A} {s : S.pt ℂ}
    (a : Cart v W F.Z.bar) (h : v.pt s = (F.targetMap q x)) (U : Set W.X)

include R matchBase in
theorem outer_fiber {m : Sp Z.B.A ⟶ Sp F.a.J.A} (hr : r ≫ F.Z.bar.π = Z.Z.bar.π ≫ m)
    (y : A.curve.X.pt ℂ)
    (same : (Sp.map Z.C.x.ψ).pt (A.curve.π.pt y) = (Sp.map Z.C.x.ψ).pt (q₀ (0,0)))
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), q₀ (t,0) = (ax.a.j t).val)
    (center : ax.y.val = Z.C.Y.H.seat (o.pt x)) :
    F.Z.bar.π.pt (outer A r y) = (F.targetMap q x) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (F.Z.bar.pt (F.targetMap q x)))
  let rightPoint := (sheet D F.m.transverse.sr (F.targetMap q x) (R.movingCenter center origin) i).val
  have eq : (Sp.map Z.C.x.ψ).pt (A.curve.π.pt y) =
      (Sp.map Z.C.x.ψ).pt (A.curve.π.pt rightPoint) :=
    same.trans (congrArg (Sp.map Z.C.x.ψ).pt
      (sheet D F.m.transverse.sr (F.targetMap q x) (R.movingCenter center origin) i).prop.2.symm)
  have e : outer A r rightPoint = i.val := R.project_right center r matchBase i
  exact (outer_same_over A r hr _ _ eq).trans ((congrArg F.Z.bar.π.pt e).trans i.prop)

include matchBase in
lemma patch (ou : IsOpen U) :
    ∃ B₀ : Set (A.curve.X.pt ℂ), Patch Φ A.totalFlip N₀ B₀ ∧
      ∀ y (z : F.Z.bar.pt (F.targetMap q x)), outer A r y = z.val → (y ∈ B₀ ↔ z ∈ window a h U) := by
  obtain ⟨B₀,op,flip,view⟩ := outer_window A a h U r ou
  have eq : Shell Φ B₀ N₀ =
      {z | z ∈ window a h U ∧ z.val.support ∈ F.Z.bar.X.unitOpen F.m.s} := by
    ext z
    change ((Φ z).val ∈ B₀ ∧ (Φ z).val ∉ N₀) ↔ _
    rw [view (Φ z).val z (R.project_right center r matchBase z),
      R.sheet_smooth center origin]
    rfl
  have large (ne : (Shell Φ B₀ N₀).Nonempty) :
      IsOpen (Shell Φ B₀ N₀) ∧ HolLarge (Shell Φ B₀ N₀) := by
    rw [eq] at ne ⊢
    exact window_large a h U _ ou (F.Z.bar.X.unitOpen F.m.s).isOpen ne
  exact ⟨B₀,⟨op,flip,fun ne => (large ne).1,fun ne => (large ne).2⟩,view⟩

include matchBase in
theorem windows [CompactSpace (F.Z.bar.pt (F.targetMap q x))]
    (move : Vary.Motion (Near.time Z.C) q₀ (q₀ (0,0))) (V : Set W.X) (ou : IsOpen U) (ov : IsOpen V)
    (cover : ∀ t, t ∈ U ∨ t ∈ V) :
    ∃ U₀ V₀ : Set (A.curve.X.pt ℂ),
      Patch Φ A.totalFlip N₀ U₀ ∧ Patch Φ A.totalFlip N₀ V₀ ∧ N₀ ⊆ U₀ ∪ V₀ ∧
      ∀ y (z : F.Z.bar.pt (F.targetMap q x)), outer A r y = z.val →
        (y ∈ U₀ ↔ z ∈ window a h U) ∧ (y ∈ V₀ ↔ z ∈ window a h V) := by
  obtain ⟨U₀,pu,hu⟩ := R.patch center origin r matchBase a h U ou
  obtain ⟨V₀,pv,hv⟩ := R.patch center origin r matchBase a h V ov
  refine ⟨U₀,V₀,pu,pv,?_,fun z i e => ⟨hu z i e,hv z i e⟩⟩
  intro z nz
  have hz := A.zero_on_nodes move nz
  have im : z ∈ Set.range (fun i => (Φ i).val) := by
    have e := (R.sheets center origin move).cover z hz nz.1
    rw [show A.totalFlip z = z from A.fixed_node hz nz.2] at e
    exact e.elim id id
  obtain ⟨i,hi⟩ := im
  have proj : outer A r z = i.val := by
    rw [← hi]
    exact R.project_right center r matchBase i
  rw [Set.mem_union,hu z i proj,hv z i proj]
  exact cover _

include matchBase in
theorem window_tests [CompactSpace (F.Z.bar.pt (F.targetMap q x))]
    (move : Vary.Motion (Near.time Z.C) q₀ (q₀ (0,0))) (V : Set W.X) (ou : IsOpen U) (ov : IsOpen V)
    (cover : ∀ t, t ∈ U ∨ t ∈ V)
    {σ₀ : S ⟶ Sp Z.B.A} (a₀ : Cart σ₀ W Z.Z.bar) (ha : a.hom = a₀.hom ≫ r) :
    ∃ U₀ V₀ : Set (A.curve.X.pt ℂ),
      Patch Φ A.totalFlip N₀ U₀ ∧ Patch Φ A.totalFlip N₀ V₀ ∧ N₀ ⊆ U₀ ∪ V₀ ∧
      (∀ y (z : F.Z.bar.pt (F.targetMap q x)), outer A r y = z.val →
        (y ∈ U₀ ↔ z ∈ window a h U) ∧ (y ∈ V₀ ↔ z ∈ window a h V)) ∧
      ∀ y (u : W.pt s), (A.D.p ≫ A.q).pt y = a₀.hom.pt u.val →
        (y ∈ U₀ ↔ u.val.support ∈ U) ∧ (y ∈ V₀ ↔ u.val.support ∈ V) := by
  obtain ⟨U₀,V₀,pu,pv,cu,view⟩ := R.windows center origin r matchBase a h U move V ou ov cover
  refine ⟨U₀,V₀,pu,pv,cu,view,?_⟩
  intro y u hy
  have eq : outer A r y = ((a.ptHomeo h) u).val := by
    change (A.D.p ≫ A.q ≫ r).pt y = a.hom.pt u.val
    rw [← Category.assoc,ha,pt.pt_comp (A.D.p ≫ A.q),pt.pt_comp a₀.hom,hy]
  have e := view y ((a.ptHomeo h) u) eq
  change (y ∈ U₀ ↔ ((a.ptHomeo h).symm (a.ptHomeo h u)).val.support ∈ U) ∧
    (y ∈ V₀ ↔ ((a.ptHomeo h).symm (a.ptHomeo h u)).val.support ∈ V) at e
  rwa [Homeomorph.symm_apply_apply] at e

theorem lift_across [CompactSpace (F.Z.bar.pt (F.targetMap q x))]
    (move : Vary.Motion (Near.time Z.C) q₀ (q₀ (0,0)))
    (kit : Vary.LoopKit A.totalTime A.curve.π.pt q₀ A.totalFlip N₀)
    {U₀ V₀ : Set (A.curve.X.pt ℂ)} (hu : Patch Φ A.totalFlip N₀ U₀)
    (hv : Patch Φ A.totalFlip N₀ V₀) (all : N₀ ⊆ U₀ ∪ V₀)
    (i : TestIndex D F.m.transverse.sr (F.targetMap q x)) :
    ∃ L : Vary.Loop A.totalTime A.curve.π.pt q₀, (L.Located kit U₀ V₀ ∨ L.Located kit V₀ U₀) ∧
      ∃ f : C(unitInterval × unitInterval,Center A.totalTime A.curve.π.pt q₀),
      (∀ t, f (0,t) = L.central t) ∧
      (∀ t, f (1,t) = A.frozenView ax.a origin (p := A.totalTime) (fun _ => rfl)
        (R.full center (across D F.m.transverse.sr (F.targetMap q x) i.2.2 t))) ∧
      ∀ t, f (t,0) = f (t,1) :=
  Central.lift_across D F.m.transverse.sr (F.targetMap q x) (R.movingCenter center origin)
    (R.moving_deck center origin) kit (R.sheets center origin move)
    hu hv all (R.sheet_node center origin) i.2.2

end Landing
end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.sheet_node
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.patch

#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.window_tests
