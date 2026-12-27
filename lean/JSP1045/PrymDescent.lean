import JSP1045.SliceDetector
import JSP1045.PrymReframed

/-! Arithmetic descent from marked curve systems generated on a finite cover. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open BettiFrame BettiFrame.Family

attribute [local instance high] RemainingTests._proof_1

def GeneratedCurves : Prop :=
  ∀ (K : Hall) (Q : SNC K.A) (z : Option (Fin 1) → (SFT.base (Sp K.A) ⟶ Q.U)),
    Injective K.a.toRingHom → IsAffineHom Q.U.π → (∀ t, Q.U.π.rdim t = 1) → Injective z →
    PathConnectedSpace (Q.U.pt (K.seat (K.loc K.zero))) →
    ∃ (J : Hall) (e : Pass J K) (R : SNC J.A) (x : Option (Fin 1) → (SFT.base (Sp J.A) ⟶ R.U))
      (a : Cart (Sp.map e.ψ) R.U Q.U) (l : ℕ) (k : Marking J (Fin l) (R.U.markCell x) 1)
      (d' : Basis (Fin l) J.A ((R.U.markCell x).HN 1)) (M : Panel 2 J (Fin l)),
      DenseFinite e ∧ e.lift J.zero = K.zero ∧ (∀ i, (Cart.base _).Comm a (x i) (z i)) ∧
      k.DefinesPeriodFrame d' M ∧ Generated M

variable {H K : Hall} {P : SNC H.A} {y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)}
    {n : Type} [Fintype n] [DecidableEq n]
    {m : Marking H n (P.U.markCell y) 1}
    {d : Basis n H.A ((P.U.markCell y).HN 1)} {V : Panel 2 H n}

set_option maxHeartbeats 1050000 in
theorem CurveAt.generated {v : Pass K H} (h : CurveAt P y v)
    (frame : m.DefinesPeriodFrame d V) (inj : Injective K.a.toRingHom)
    (test : GeneratedCurves) : Generated (V.pull v) := by
  let := inputMixed
  let := inputLog
  let := MarkArtin.laws
  let := MarkArtin.maps
  let := @MetricVelocity.of_prerequisites MarkArtin.kit
  obtain ⟨Q,T,c,z,b,aff,dim,iz,comm,fib⟩ := h
  obtain ⟨J,e,R,x,a,l,k,d',M,pe,et,cx,fr,hm⟩ := test K Q z inj aff dim iz fib.1
  let p := T.cart (Sp.map e.ψ)
  let g := a.liftMap p b
  have hg : a.Comm p g b := Cart.comm_liftMap ..
  have eq : Sp.map e.ψ ≫ Sp.map v.ψ = Sp.map (v.comp e).ψ := (Sp.map_comp ..).symm
  let r := (p.comp c).cast eq
  have hw (i) : (Cart.base _).Comm r (x i ≫ g) (y i) :=
    comm_chain eq ((cx i).comp hg) (comm i)
  have E : (Sp.map e.ψ).pt (J.seat (J.loc J.zero)) = K.seat (K.loc K.zero) :=
    e.seatOfEq ((e.loc_lift J.zero).symm.trans (congrArg K.loc et))
  have rf := (fiber_change E hg).mpr fib
  have pc := rf.1
  obtain ⟨j,hj⟩ := markMap_square_cart _ r hw
  obtain ⟨q,mono⟩ := slice_after_pull (compatible P y) frame fr (v.comp e)
    (Along.isCart_pairCart hj) g (fun _ => rfl) J.zero rf.2
  have ex : ∃ u : ((V.pull v).pull e).Map M, u.Mono := by
    rw [← Panel.pull_comp]
    exact ⟨q,mono⟩
  obtain ⟨u,hu⟩ := ex
  exact hm.sub pe u hu

open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open BettiFrame BettiFrame.Family
attribute [local instance] Tangent.Edge.current
attribute [local instance high] RemainingTests._proof_1

set_option maxHeartbeats 850000 in
theorem arithmetic_from_generated (test : GeneratedCurves) : GrowthAndArithmetic := by
  intro H P y hi inj G d x pres L g Q z a n m dR V pg comm lat frame int bet
  have up := growth_test H P y hi inj G d x pres L g Q z a n m dR V pg comm lat frame int bet
  refine ⟨fun hv => PanelGrowth.SemiBound.upper hv (up hv),?_⟩
  intro hv K u C D J f i b pu et fin surj good
  have df := (DenseFinite.principal pu).comp (DenseFinite.cover fin surj)
  obtain ⟨B,v,pv,ic,hc⟩ := curves_over pres inj g pg a comm (u.comp f) df
  have sub := hc.generated frame ic test
  rw [Panel.pull_comp] at sub
  have real := sub.sub (V := V.pull (u.comp f)) (DenseFinite.principal pv)
    (.id _) Panel.Map.mono_id
  have w := FrobWeight.weight (Q := Q) frame b
  exact Generated.measured (g.le hi) u C D f b good w real

theorem semi_from_generated (live : Availability.Live)
    (test : GeneratedCurves) : SemiabelianTarget :=
  semi_from_growth_arithmetic live (arithmetic_from_generated test)

end JSP1045.HallTile
#print axioms JSP1045.HallTile.semi_from_generated
