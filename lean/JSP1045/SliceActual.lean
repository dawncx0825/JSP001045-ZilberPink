import JSP1045.SliceLocalChart
import JSP1045.SliceGeneric
import JSP1045.SliceAnchor

/-! The auxiliary curve and its map exist for the actual semiabelian
input on every generically finite chart. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open BettiFrame BettiFrame.Family
attribute [local instance] expTheory AGp.GeometryTheory.assemblyStep

variable {H J K : Hall} {P : SNC H.A} {y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)}
    {G : AGp (Sp ℂ)} {d : G.SemiData} {x : G.ratPt}

def CurveAt (P : SNC H.A) (y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)) (v : Pass K H) : Prop :=
  ∃ (Q : SNC K.A) (T : SchFT K.A) (c : Cart (Sp.map v.ψ) T P.U)
    (z : Option (Fin 1) → (SFT.base (Sp K.A) ⟶ Q.U)) (b : Q.U ⟶ T),
    IsAffineHom Q.U.π ∧ (∀ t, Q.U.π.rdim t = 1) ∧ Injective z ∧
    (∀ j, (Cart.base _).Comm c (z j ≫ b) (y j)) ∧ SliceFiber (K.seat (K.loc K.zero)) b

set_option maxHeartbeats 870000 in
theorem first_curve [GeometricPeriods.Tin] {s : H.Mark}
    (pres : Presents d P y s x)
    (σ : FractionRing H.A →+* ℂ) (h : σ.comp (Generic.into H.A) = (H.loc s).toRingHom) :
    ∃ (K : Hall) (e : Pass K H), e.Principal ∧ e.lift K.zero = s ∧ CurveAt P y e := by
  let φ := Generic.into H.A
  let Q := P.baseChange (Sp.map φ)
  let a := (P.cart (Sp.map φ)).U
  let z i := (Cart.base (Sp.map φ)).liftMap a (y i)
  have comm (i) : (Cart.base _).Comm a (z i) (y i) := Cart.comm_liftMap ..
  obtain ⟨b,hb⟩ := pres
  have eq : Sp.map σ ≫ Sp.map φ = Sp.map (H.loc s).toRingHom :=
    (Sp.map_comp ..).symm.trans (congrArg Sp.map h)
  obtain ⟨c,-⟩ := factorSections b a eq hb comm
  have pe : (Sp.map σ).pt q = Sp.pt σ := by simp [q]
  let w := c.ptHomeo pe
  have : PathConnectedSpace (G.alg.pt q) := d.good.pathConnected q
  have : PathConnectedSpace ((P.U.baseChange (Sp.map φ)).pt (Sp.pt σ)) :=
    w.surjective.pathConnectedSpace w.continuous
  have : IsQuasiProjective (P.U.baseChange (Sp.map φ)).π := by
    change IsQuasiProjective Q.U.π
    have := IsProjective.isQuasiProjective Q.bar.π
    have := IsQuasiProjective.of_isImmersion Q.j.hom
    rw [← Q.j.over]
    infer_instance
  have : Smooth (P.U.baseChange (Sp.map φ)).π := inferInstanceAs (Smooth Q.U.π)
  have fp : IsFP P.U.π := by constructor
  obtain ⟨K,e,R,T,r,u,g,p,l,w⟩ := Generic.chart_curve y fp s σ h
  exact ⟨K,e,p,l,R,T,r,u,g,w⟩

theorem principal_generic {e : Pass K J} (pe : e.Principal) {s : J.Mark}
    (l : e.lift K.zero = s) (inj : Injective (J.loc s).toRingHom) :
    Injective K.a.toRingHom := by
  obtain ⟨r,p⟩ := pe
  let := e.ψ.toAlgebra
  have := p.away
  have eq : e.toHom.pt K.a = J.loc s := by
    rw [← K.loc_zero, ← e.loc_lift, l]
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj r x
  have hb' : J.loc s b = 0 := by
    rw [← eq]
    change K.a.toRingHom (algebraMap J.A K.A b) = 0
    rw [← hb, map_mul, hx, zero_mul]
  have zb : b = 0 := inj (hb'.trans (map_zero _).symm)
  rw [zb,map_zero] at hb
  exact (mul_eq_zero.mp hb).resolve_right (pow_ne_zero _ p.unit.ne_zero)

theorem actual_curve (pres : PresentsAt d P y H.a x) (inj : Injective H.a.toRingHom)
    (v : Pass J H) (dv : DenseFinite v) :
    ∃ (K : Hall) (e : Pass K J), e.Principal ∧ Injective K.a.toRingHom ∧ CurveAt P y (v.comp e) := by
  let := GeometricPeriods.Tin.of_prerequisites
  obtain ⟨t,σ,eq,h⟩ := dv.generic_field inj
  have eq' : H.loc (v.lift t) = H.a := (v.loc_lift t).trans eq
  have p : Presents d P y (v.lift t) x := by
    unfold Presents
    rw [eq']
    exact pres
  obtain ⟨Q,z,a,ha,-⟩ := base_sections v P y
  obtain ⟨K,e,pe,l,R,T,c,u,b,aff,dim,iu,hu,fib⟩ :=
    first_curve (p.pull a ha) σ h
  have ec : Sp.map e.ψ ≫ Sp.map v.ψ = Sp.map (v.comp e).ψ := (Sp.map_comp ..).symm
  have ig : Injective (J.loc t).toRingHom := by
    rw [← h]
    exact σ.injective.comp (IsFractionRing.injective J.A _)
  exact ⟨K,e,pe,principal_generic pe l ig,R,T,(c.comp a).cast ec,u,b,aff,dim,iu,
    fun j => comm_chain ec (hu j) (ha j),fib⟩

end JSP1045.HallTile
#print axioms JSP1045.HallTile.actual_curve
