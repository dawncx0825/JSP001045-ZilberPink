import JSP1045.PrymNearForget
import JSP1045.PrymNodeStiff
import JSP1045.PrymGraphReturn
import JSP1045.PrymAntiRoutes
import JSP1045.PrymFilRatio
import JSP1045.PrymNodeCenter
import JSP1045.PrymOpenLanding




/-! The arithmetic stabilizer of a rational graph vector is open on
every specialization, including a nongeneric marked curve. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function Filter Matrix _root_.Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
local notation "K" => ℚ_[2]
local notation "ρ" => algebraMap ℚ K
variable {T J : Hall} {l : Type} [Fintype l] [DecidableEq l]
    {Y : SNC J.A} {D : SchFT J.A} {i : D ⟶ Y.U} [Etale D.π] [IsProjective D.π]
    {Q : ArithmeticSystem 2 J l} {k : Marking J l (Cell.pair i) 1}

theorem graph_fixed (fr : k.DefinesArithmeticTransport Q) (t : J.Mark) (w : l → ℚ)
    (h : forgetB (J.seat (J.loc t)) ℚ 1 i ((k.b t).equivFun.symm w) = 0)
    (v : Pass T J) : ∀ᶠ q in 𝓝 (1 : T.Anchor),
      ((Q.pull v).tr T.zero T.zero q).val *ᵥ (ρ ∘ w) = ρ ∘ w := by
  obtain ⟨s,inj⟩ := J.dense_loc_injective.nonempty
  obtain ⟨a,b⟩ := NodeOrbit.stiff_node J Y i
  let γ : Matrix l Unit ℚ := Matrix.of fun i _ => w i
  have gc : GraphColumns k s γ := fun _ => (FaceFrame.forget_uniform k Q fr a b t s w).mp h
  filter_upwards [graph_specialize Q (graph_columns fr (s := s) inj gc) v T.zero] with q eq
  exact funext fun i => congrArg (fun A : Matrix l Unit K => A i ()) eq

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.graph_fixed
end



/-! Scalarity passes along the actual marked Cartesian square. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Bank
open AlgebraicGeometry CategoryTheory SFT
open Filter _root_.Topology Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart FlagGeneration.CurveDetection
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable [Current] {S T D J F : Hall} {b : CurveInduction S} {c : CurveInduction T}
    {o : Hom D b.Y.H} {j : Hom J c.Y.H}
    (z : o.ψ b.t = 0) (e : j.ψ c.t = 0) (w : Pass J D)
    (d : Hom c.Y.H b.Y.H) (v : Pass (H c) (H b))
    (time : d.ψ b.t = c.t) (comm : b.star.loc.comp v.toHom = d.comp c.star.loc)
    (base : d.comp j = o.comp w.toHom)
    {u : Pass J T} (r : c.x.comp j = u.toHom)
    (a : MarkedRay (H c) (basicEdge c j e) (J.loc J.zero).toRingHom)

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (R : Coeff (H c) n) {P : ArithmeticSystem 2 (H b) m}
    {X : SchFT (H c).A} {σ : X ⟶ X} {Y : SchFT (H b).A} {τ : Y ⟶ Y}
    [Smooth X.π] [IsProjective X.π]
    (M : AntiMarking X σ R.toArithmeticSystem) (N : AntiMarking Y τ P)
    (k : Cart (Sp.map v.ψ) X Y) (commutes : k.Comm k σ τ)
local notation "dest" => directRay (b := b) (c := c) z e w d v time comm base a

include commutes M N in
theorem scalar_relay (Q : Matrix n n ℚ) (sq : Q * Q = 0)
    (inert : (R.tr _ _ a.inertia).val = 1 + Q.map ρ)
    (sc : ∀ᶠ q in 𝓝 (1 : J.Anchor), ∃ t : ℚ_[2],
      (P.tr _ _ ((dest).up dest (w.sendLift J.zero J.zero q))).val *
        ((P.tr _ _ (dest).inertia)⁻¹.val - 1) =
        t • ((P.tr _ _ (dest).inertia)⁻¹.val - 1)) :
    Graph.ProjectiveAt a R Q := by
  obtain ⟨C,h,_,tr⟩ := M.match_cart N v k commutes (a.lift 1)
  apply Graph.projective_of_transfer a R C h.1 sq (I := P.tr _ _ (dest).inertia) ?_
    (fun q => (P.tr _ _ ((dest).up dest (w.sendLift J.zero J.zero q))).val) ?_ sc
  · rw [← inert,← direct_inertia (b := b) (c := c) z e w d v time comm base a]
    exact tr _
  intro q
  rw [← direct_up (b := b) (c := c) z e w d v time comm base a a]
  exact tr _

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.scalar_relay
end



/-! Named sections on the specialized parameter locus. Their images in
the proper model give algebraic interpolation points, and the same
sections give retained nodes on the open central fiber. -/
noncomputable section
set_option maxHeartbeats 370000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Central

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    (e : Pass V F.a.J)

theorem original_points (pe : e.Pointed) (hz : ∀ i, e.ψ (F.a.coord i) = 0)
    (inj : Injective K.a.toRingHom) (iz : Injective z) :
    ∃ d : I → (Sp V.A ⟶ F.Z.U.X),
      (∀ i, d i ≫ F.Z.U.π = Sp.map e.ψ) ∧
      (∀ i, (d i).rawMap F.sectionU = 0) ∧
      Injective (fun i => Sp.map V.a.toRingHom ≫ d i ≫ F.Z.j.hom) := by
  let g := F.a.proj.comp e
  let a := F.Z.U.cart (Sp.map e.ψ)
  let r := F.ambient e a
  let v (i : I) := (Cart.base _).liftMap r (z i)
  have hv (i) : (Cart.base _).Comm r (v i) (z i) := Cart.comm_liftMap ..
  let d i := (v i).hom ≫ a.hom
  have trace (i) : d i ≫ F.b.U.hom = Sp.map g.ψ ≫ (z i).hom := by
    unfold d
    rw [Category.assoc]
    exact (hv i).eq
  refine ⟨d,fun i => ?_,fun i => ?_,?_⟩
  · unfold d
    rw [Category.assoc,a.pb.w,← Category.assoc,(v i).over]
    exact Category.id_comp _
  · unfold d
    rw [Scheme.Hom.comp_rawMap,RingHom.comp_apply,F.specialize e a hz,← RingHom.comp_apply,
      ← Scheme.Hom.comp_rawMap,(hv i).eq,Scheme.Hom.comp_rawMap,RingHom.comp_apply]
    have eq := M.m.mark_zero i
    change ((z i).hom ≫ X.j.hom).rawMap M.m.s = 0 at eq
    rw [Scheme.Hom.comp_rawMap,RingHom.comp_apply] at eq
    rw [eq,map_zero]
  · intro i j h
    have he : Sp.map V.a.toRingHom ≫ d i = Sp.map V.a.toRingHom ≫ d j := by
      apply (cancel_mono F.Z.j.hom).mp
      rw [Category.assoc,Category.assoc]
      exact h
    have f := congrArg (fun p => p ≫ F.b.U.hom) he
    have pg : g.Pointed := F.a.proj_pt.comp pe
    have em : Sp.map V.a.toRingHom ≫ Sp.map g.ψ = Sp.map K.a.toRingHom := by
      rw [← Sp.map_comp]
      exact congrArg (fun q : K.Pt => Sp.map q.toRingHom) pg.anchored
    rw [Category.assoc _ (d i),Category.assoc _ (d j),trace,trace,← Category.assoc,← Category.assoc _ _ (z j).hom,em] at f
    have := Deligne.dominant_sp_map _ inj
    apply iz
    apply SFT.Hom.ext'
    exact ext_of_isDominant_of_isSeparated X.U.π ((z i).over.trans (z j).over.symm) _ f

theorem named_nodes (E : F.Split) (d : I → (Sp V.A ⟶ F.Z.U.X))
    (hd : ∀ i, d i ≫ F.Z.U.π = Sp.map e.ψ)
    (hm : ∀ i, (d i).rawMap F.sectionU = 0) (s : V.Pt) :
    ∃ v : I → (nodes (X := F.Z.U) E F.regular).pt (F.targetMap e s),
      ∀ i, (F.Z.j.an _ ((glue E F.regular).an _ (v i))).val.hom =
        Sp.map s.toRingHom ≫ d i ≫ F.Z.j.hom := by
  have h (i) := (agree E (d i) F.regular (two_raw (K := V) _ (𝟙 _))).mpr (hm i)
  let a i : Sp V.A ⟶ meet E F.regular := (square E F.regular).lift _ _ (h i)
  have ha (i) : a i ≫ node E F.regular = d i := (square E F.regular).lift_fst ..
  have comm (i) : a i ≫ (nodes (X := F.Z.U) E F.regular).π = Sp.map e.ψ := by
    change a i ≫ node E F.regular ≫ F.Z.U.π = _
    rw [← Category.assoc,ha,hd]
  let v (i : I) : (nodes (X := F.Z.U) E F.regular).pt (F.targetMap e s) :=
    ⟨(a i).pt (V.seat s), by erw [← Scheme.pt.pt_comp,comm]; exact e.toHom.seat s⟩
  refine ⟨v,fun i => ?_⟩
  change ((Sp.map s.toRingHom ≫ a i) ≫ node E F.regular) ≫ F.Z.j.hom = _
  rw [Category.assoc (Sp.map s.toRingHom) (a i),ha,Category.assoc]

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.original_points
#print axioms JSP1045.Prym.NodeOrbit.Family.named_nodes
end
