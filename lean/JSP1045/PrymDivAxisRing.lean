import JSP1045.PrymNodeAxisValues
import JSP1045.PrymFilAxisTests
import JSP1045.PrymDivWritten
import JSP1045.PrymNodeAxisDiagram

/-! Generic localization and the actual deformation. Commutativity
is checked in the parameter ring before taking any complex fibre. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 220000
namespace JSP1045.Prym.Graph.Generic
open AlgebraicGeometry CategoryTheory SFT Function
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {K J S H : Hall} {α δ : Type} [Finite α] [Finite δ]
    {C : FreeBase (hallChart J) α} {B : FreeBase (hallChart H) δ}
    (u : Pass J K) (o : Hom S C.Y.H)
    (w : Pass H S) (d : Hom B.Y.H C.Y.H) (v : Pass B.star.U.H C.star.U.H)
    (comm : C.star.loc.comp v.toHom = d.comp B.star.loc)
    (base : C.x.comp d = (C.x.comp o).comp (w.toHom.comp B.x))
local notation "ι" => B.star.loc.ψ.comp (B.x.ψ.comp w.ψ)

include comm in
theorem ring_time :
    ((incl ι).comp v.ψ).comp C.star.loc.ψ =
      (incl ι).comp (B.star.loc.ψ.comp d.ψ) := by
  have h : v.ψ.comp C.star.loc.ψ = B.star.loc.ψ.comp d.ψ :=
    congrArg (fun t : Hom B.star.U.H C.Y.H => t.ψ) comm
  rw [RingHom.comp_assoc,h]

include base in
theorem ring_base :
    (coeff ι).comp ((algebraMap S.A (FractionRing S.A)).comp
      (o.ψ.comp (C.x.ψ.comp u.ψ))) =
        ((incl ι).comp (B.star.loc.ψ.comp d.ψ)).comp (C.x.ψ.comp u.ψ) := by
  have h : d.ψ.comp C.x.ψ = (B.x.ψ.comp w.ψ).comp (o.ψ.comp C.x.ψ) :=
    congrArg (fun t : Hom B.Y.H J => t.ψ) base
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply,coeff_incl]
  exact congrArg (fun t => incl ι (B.star.loc.ψ t)) (DFunLike.congr_fun h (u.ψ x)).symm

include comm base in
theorem ring_old :
    (coeff ι).comp ((algebraMap S.A (FractionRing S.A)).comp
      (o.ψ.comp (C.x.ψ.comp u.ψ))) =
        ((incl ι).comp v.ψ).comp ((C.star.loc.ψ.comp C.x.ψ).comp u.ψ) := by
  refine (ring_base (C := C) (B := B) u o w d base).trans ?_
  rw [← ring_time (C := C) (B := B) w d v comm]
  rfl

include base in
theorem square_old :
    Sp.map ((incl ι).comp (B.star.loc.ψ.comp d.ψ)) ≫ Sp.map (C.x.ψ.comp u.ψ) =
      Sp.map (coeff ι) ≫ Sp.map ((algebraMap S.A (FractionRing S.A)).comp
        (o.ψ.comp (C.x.ψ.comp u.ψ))) := by
  rw [← Sp.map_comp,← Sp.map_comp,ring_base (C := C) (B := B) u o w d base]

end JSP1045.Prym.Graph.Generic
#print axioms JSP1045.Prym.Graph.Generic.ring_old
#print axioms JSP1045.Prym.Graph.Generic.square_old
end

/-! Use the same smooth curve for the interior period coordinates
and for the map to the total space including the central fibre. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 480000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory SFT Function
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {H : Hall}
    {P : InteriorCover W u C} (c : Cart (Sp.map C.star.loc.ψ) P.curve F.curve)
    (root : c.hom.rawMap F.D.y = P.D.y)
    (proj : c.hom ≫ F.D.p ≫ F.q = P.D.p ≫ P.q)
    {v : Pass H C.star.U.H} {X' : SchFT H.A}
    (r : Cart (Sp.map v.ψ) X' P.curve)
    {k R : Type} [Field k] [CommRing R] {Y : SNC k} {A : SchFT R}
    {i : H.A →+* R} {φ : k →+* R} {σ : K.A →+* k}
    (a : Cart (Sp.map σ) Y.bar X) (q : Cart (Sp.map φ) A Y.bar)
local notation "ρ" => i.comp v.ψ

include root proj in
theorem axis_family [IsProjective X'.π]
    (e : φ.comp σ = (ρ).comp ((C.star.loc.ψ.comp C.x.ψ).comp u.ψ)) :
    ∃ (Z : SchFT R) (p : Z ⟶ A)
      (b : Cart (Sp.map i) Z X')
      (j : Cart (Sp.map ((ρ).comp C.star.loc.ψ)) Z F.curve),
      Smooth Z.π ∧ IsProjective Z.π ∧ j.hom = b.hom ≫ r.hom ≫ c.hom ∧
      j.hom ≫ F.D.p ≫ F.q = (p.hom ≫ q.hom) ≫ a.hom ∧
      RootUniversal (q.hom.lineMap (a.hom.lineMap L))
        (movingDisc (P := Y) (X := A) (ρ (C.star.loc.ψ C.t))
          (fun l => ρ (C.star.loc.ψ (C.k l)))
          q.hom (a.hom.rawMap s) (a.hom.rawMap h) (fun l => a.hom.rawMap (W.w l)))
        p.hom (j.hom.rawMap F.D.y) := by
  obtain ⟨Z,p,k₀,sm,sq,rt⟩ := actual_family (Q := Y) P a q e
  obtain ⟨b,hb⟩ := cart_factor (g := i) r k₀
  let j := (k₀.comp c).cast (Sp.map_comp _ _).symm
  have hj : j.hom = k₀.hom ≫ c.hom := rfl
  refine ⟨Z,p,b,j,sm,IsProjective.of_isPullback b.pb inferInstance,?_,?_,?_⟩
  · rw [hj,← Category.assoc,hb]
  · rw [hj,Category.assoc,proj]
    exact sq.trans (Category.assoc p.hom q.hom a.hom).symm
  · have hy : j.hom.rawMap F.D.y = k₀.hom.rawMap P.D.y := by
      rw [hj,Scheme.Hom.comp_rawMap]
      exact congrArg k₀.hom.rawMap root
    rw [hy]
    exact rt

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.axis_family
end

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Graph.Generic
open AlgebraicGeometry CategoryTheory Function SFT Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open scoped unitInterval

variable {K J S H : Hall} {δ : Type} [Fintype δ]
    {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C)
    {B : FreeBase (hallChart H) δ} [Fintype B.ι]
    (o : Hom S C.Y.H)
    (w : Pass H S) (d : Hom B.Y.H C.Y.H) (v : Pass B.star.U.H C.star.U.H)
    (comm : C.star.loc.comp v.toHom = d.comp B.star.loc)
    (base : C.x.comp d = (C.x.comp o).comp (w.toHom.comp B.x))
local notation "ι" => B.star.loc.ψ.comp (B.x.ψ.comp w.ψ)
local notation "σ" => (algebraMap S.A (FractionRing S.A)).comp (o.ψ.comp (C.x.ψ.comp u.ψ))
local notation "ρ" => ((incl ι).comp v.ψ).comp C.star.loc.ψ

variable {P : SNC (FractionRing S.A)} {A Y : SchFT (Rx (B.star.loc.ψ.comp (B.x.ψ.comp w.ψ)))}
    (j : Cart (Sp.map (((incl (B.star.loc.ψ.comp (B.x.ψ.comp w.ψ))).comp v.ψ).comp C.star.loc.ψ)) Y F.curve) (a : Cart (Sp.map ((algebraMap S.A (FractionRing S.A)).comp (o.ψ.comp (C.x.ψ.comp u.ψ)))) P.bar X)
    (p : Y ⟶ A) (q : Cart (Sp.map (coeff (B.star.loc.ψ.comp (B.x.ψ.comp w.ψ)))) A P.bar)
    {φ : FractionRing S.A →+* ℂ} {β : ℂ → (Sp (Rx (B.star.loc.ψ.comp (B.x.ψ.comp w.ψ)))).pt ℂ}
    {x : B.Y.Pt} {Q : ℂ × I → (Sp C.Y.A).pt ℂ} {y : ℝ → B.star.U.H.Mark}
    {z : (Sp C.Y.A).pt ℂ}
    (cal : B.Calibrated w x d.ψ Q y φ β)
    (motion : Near.Vary.Motion (Near.time C) Q z)

include comm base cal motion in
theorem axis_realized
    (sq : j.hom ≫ F.D.p ≫ F.q = (p.hom ≫ q.hom) ≫ a.hom) :
    F.AxisDiagram (P := P) j a p q (Sp.pt φ) β (fun t => Q (t,1)) ∧
    ∃ c : W.ι → ℂ → ℂ, (∀ l, AnalyticAt ℂ (c l) 0) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), (β t).toRingHom (ρ C.t) = t ∧
        ∀ l, (β t).toRingHom (ρ (C.k l)) = c l t := by
  have ht := ring_time (C := C) (B := B) w d v comm
  refine ⟨⟨sq,?_,motion.hol,?_⟩,FreeBase.last_coefficients (ρ) motion ?_⟩
  · rw [ht]
    exact square_old (C := C) (B := B) u o w d base
  · filter_upwards [cal.along] with t h
    rw [ht]
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · filter_upwards [cal.along] with t h
    rw [ht]
    exact h.2.2.2

end JSP1045.Prym.Graph.Generic
#print axioms JSP1045.Prym.Graph.Generic.axis_realized

