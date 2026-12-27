import JSP1045.PrymStrongResult
import JSP1045.PrymFixedPool
import JSP1045.PrymOpenCover

/-! For the final pure panel the last denominator removal uses a
coordinate chart containing the original base coordinates. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi


variable {K H : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X z N)
    {α : Type} [Finite α] (B : FreeBase (hallChart H) α)
    (o : Hom K B.Y.H) (P : SchFT B.star.U.A) (τ : P ⟶ P)

variable {B o P τ}
theorem keep_chart_fixed (mz : Z.C.Flexible) (h : Z.StrongAt B o P τ)
    (r : Z.C.star.U.A) (hr : r ≠ 0) :
    ∃ (Y : MarkedSmoothing X z N) (f : Pass Y.C.star.U.H Z.C.star.U.H)
      (j : SFT.Cart (Sp.map f.ψ) Y.cov.curve Z.cov.curve), Y.C.Flexible ∧ Y.C.FixedCoords ∧
      Y.StrongAt B o P τ ∧ IsUnit (f.ψ r) ∧
      f.ψ Z.C.time = Y.C.time ∧ j.Comm j Y.cov.flip Z.cov.flip := by
  obtain ⟨J,u,C,d,p,op,pu,rad,ft,fixed,a,face,unit⟩ := mz.fixed_avoid Z.injective_anchor r hr
  obtain ⟨Q,j,hj⟩ := Z.cov.rechart a
  have tm : IsUnit (C.time^2-1) := by
    simpa only [map_sub,map_pow,map_one,a.time] using Z.time.map p.ψ
  obtain ⟨leg,ell,pull,spec,span⟩ := C.clock tm
  let Y : MarkedSmoothing X z N :=
    ⟨Z.B,Z.g,Z.Z,Z.w,Z.a,Z.dg,Z.pg,Z.inj,Z.marks,Z.m,Z.W,J,Z.u.comp u,C,
      Z.localize.comp op,Z.point.comp pu,tm,Q,leg,ell,pull,spec,span⟩
  have h' : StrongTrace C Q.curve Q.flip B o P τ :=
    StrongTrace.move (A := Z.C) (X := Z.cov.curve) (σ := Z.cov.flip)
      (u := u) (d := d) (p := p) (j := j) h op pu rad face hj
  exact ⟨Y,p,j,ft,fixed,h',unit,a.time,hj⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.keep_chart_fixed

end
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.CurveDetection
open Analytic Betti NodeOrbit Pure JSP1045.BettiFrame

variable {K H : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X z N)
    {α : Type} [Finite α] {B : FreeBase (hallChart H) α}
    {o : Hom K B.Y.H} {P : SchFT B.star.U.A} {τ : P ⟶ P}

theorem keep_realize_fixed [StiffGeometry] (mz : Z.C.Flexible) (h : Z.StrongAt B o P τ)
    (pp : PurePanel Z.C.star.U.H Z.cov.curve Z.cov.flip) :
    ∃ (Y : MarkedSmoothing X z N) (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      Y.StrongAt B o P τ ∧ Y.C.Centered ∧ Y.C.FixedCoords ∧ V.Good ∧ V.w = 1 ∧
      MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧ Z.Source Y V := by
  have : Smooth Z.cov.curve.π := Z.cov.smooth
  have := Z.cov.proj_curve
  obtain ⟨k,Q,r,hr,disp,hq,pc⟩ := pp.prepare
  obtain ⟨Y,f,a,ft,fixed,mv,w,tm,eq⟩ := Z.keep_chart_fixed mz h r hr
  obtain ⟨V,hv⟩ := pc f w
  refine ⟨Y,k,V,mv,ft.centered Y.injective_anchor,fixed,hv.good,hv.weight,?_,f,a,Q,tm,eq,disp,hv⟩
  rw [hv.arithmetic]
  exact hq.pull Z.cov.stiff (f := f) a eq

theorem keep_rich_fixed (mz : Z.C.Flexible) (h : Z.StrongAt B o P τ)
    (hd : ∀ x, X.U.π.rdim x = 1) (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) :
    ∃ (D Y : MarkedSmoothing X z N) (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      Y.StrongAt B o P τ ∧ Y.C.Centered ∧ Y.C.FixedCoords ∧ V.Good ∧ V.w = 1 ∧
      MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧
      D.Source Y V ∧ (Y.coupled V).Good ∧ (Y.coupled V).w = 0 ∧
      Rich (Y.coupled V).toArithmeticSystem := by
  let := Analytic.Connectivity.assemblyStep
  let : Betti.StiffGeometry := @Betti.StiffGeometry.assemblyStep
    Betti.AnalyticMoves.assemblyStep Betti.StiffTopology.assemblyStep
  obtain ⟨D,ft,a,pp⟩ := Z.keep_pure_exact mz h
  obtain ⟨Y,k,V,e,c,fixed,hv,w,act,s⟩ := D.keep_realize_fixed ft a pp
  obtain ⟨g,w'⟩ := Y.coupled_good V hv w
  exact ⟨D,Y,k,V,e,c,fixed,hv,w,act,s,g,w',Y.minus_rich hd pc V act⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.keep_rich_fixed

end
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory SFT Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open MarkedSmoothing HallTile
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection

variable {K V T : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e) (he : e.Principal) (g : Pass T A.S)

theorem realize_inner_fixed (flex : A.C.Flexible) (inj : Injective T.a.toRingHom)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) :
    ∃ (D Y : MarkedSmoothing (K := T) (A.ground g) (A.groundMarks g) N)
      (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      Y.StrongAt A.C (A.o.comp g.toHom) (A.smoothing he).cov.curve (A.smoothing he).cov.flip ∧
      Y.C.Centered ∧ Y.C.FixedCoords ∧ V.Good ∧ V.w = 1 ∧
      MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧
      D.Source Y V ∧ (Y.coupled V).Good ∧ (Y.coupled V).w = 0 ∧
      Rich (Y.coupled V).toArithmeticSystem := by
  obtain ⟨Z,h,c⟩ := A.specialize_exact he g flex inj
  exact Z.keep_rich_fixed h c (A.ground_dim g dim) (A.ground_connected g pc)

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.realize_inner_fixed

end
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory SFT Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open MarkedSmoothing HallTile
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection

variable {K V T S : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e) (he : e.Principal) (g : Pass T A.S) (j₀ : Pass S T)

open OAI.NumberTheory.Transcendence Betti

theorem withStrongInner (flex : A.C.Flexible) (inj : Injective S.a.toRingHom)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    {C : Prop} (goal : ∀
    {I' : Type} {X' : SNC S.A} {z' : I' → (base (Sp S.A) ⟶ X'.U)}
    (Z₁ Y₁ : MarkedSmoothing X' z' N) {k₁ : ℕ}
    (V₁ : Coeff Y₁.C.star.U.H (Fin k₁)),
    (∀ x, X'.U.π.rdim x = 1) → PathConnectedSpace (X'.U.pt (S.seat (S.loc S.zero))) →
    Y₁.StrongAt A.C ((A.o.comp g.toHom).comp j₀.toHom)
      (A.smoothing he).cov.curve (A.smoothing he).cov.flip →
    Y₁.C.Centered → Y₁.C.FixedCoords → V₁.Good → V₁.w = 1 →
    MinusAction Y₁.C.star.U.H Y₁.cov.curve Y₁.cov.flip V₁.toArithmeticSystem →
    Z₁.Source Y₁ V₁ → (Y₁.coupled V₁).Good → (Y₁.coupled V₁).w = 0 →
    C) : C := by
  have inner := A.realize_inner_fixed he (g.comp j₀) flex inj dim pc
  obtain ⟨D,Y,k,V,c,ctr,fixed,good,w,act,src,cg,cw,_⟩ := inner
  exact @goal (Fin 0) (A.ground (g.comp j₀)) (A.groundMarks (g.comp j₀)) D Y k V
    (A.ground_dim (g.comp j₀) dim) (A.ground_connected (g.comp j₀) pc)
    c ctr fixed good w act src cg cw

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.withStrongInner
