import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleLemmas
import JSP1045.PrymDivExtend

/-! Pullback of a free smoothing base along an étale map, including
the original time and parameters on the complete chart. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport Analytic AG
open MvPolynomial

variable {S T : Hall} {α : Type} [Finite α] (B : FreeBase (hallChart S) α)
    (f : Hom T S)
    {R : Type} [CommRing R] [Algebra T.E R] {u : T.A →+* R} {v : B.Y.A →+* R}
    (p : Pull f B.x le_rfl f.le u v)

include p in
lemma reach_change (hf : f.ψ.Etale) (g : MvPolynomial B.ι T.E) (ng : g ≠ 0) :
    ∃ d : R →ₐ[T.E] T.A, d.toRingHom.comp u = RingHom.id T.A ∧ d (v B.t) = 0 ∧
      d (aeval (v ∘ B.ξ) g) ≠ 0 := by
  obtain ⟨a,na,r⟩ := descend_poly f g ng
  obtain ⟨j,hj,t,ne⟩ := B.reach a na
  have e : (RingHom.id T.A).comp f.ψ = (f.ψ.comp j.ψ).comp B.x.ψ := by
    rw [RingHom.comp_assoc,show j.ψ.comp B.x.ψ = RingHom.id S.A from congrArg Hom.ψ hj]
    rfl
  obtain ⟨d,⟨du,dv⟩,_⟩ := p.universal _ _ ⟨fun _ => rfl,(j.comp f).comm,e⟩
  have cv (b) : d (v b) = f.ψ (j.ψ b) := RingHom.congr_fun dv b
  refine ⟨d,du,by rw [cv,t,map_zero],?_⟩
  let h := d.toRingHom.comp (aeval (R := T.E) (v ∘ B.ξ)).toRingHom
  let w := (IntermediateField.inclusion f.le).toRingHom
  have eq : h.comp (MvPolynomial.map w) = (f.ψ.comp j.ψ).comp (aeval (R := S.E) B.ξ).toRingHom := by
    apply ringHom_ext
    · intro c
      simpa [h,w] using ((j.comp f).comm c).symm
    · intro i
      simpa [h] using cv (B.ξ i)
  intro z
  have zz : h g = 0 := z
  have nx : f.ψ (j.ψ (aeval B.ξ a)) ≠ 0 := (map_ne_zero_iff _ (etale_injective hf)).mpr ne
  apply nx
  refine (RingHom.congr_fun eq a).symm.trans ?_
  change h (MvPolynomial.map w a) = 0
  have hd := map_dvd h r
  rw [zz,zero_dvd_iff] at hd
  exact hd

private def oldPoint (hv : Aligns B.Y.H f.le v) (x : Sol (algebraMap T.E ℂ) R) : B.Y.Pt :=
  ⟨x.toRingHom.comp v,fun c => (congrArg x (hv c)).trans (x.commutes _)⟩

include p in
lemma indep_change :
    Set.InjOn (fun x : Sol (algebraMap T.E ℂ) R =>
      ((x.comp (⟨u,p.square.left⟩ : T.A →ₐ[T.E] R),x (v B.t)),x ∘ (v ∘ B.k)))
      {x | x (v B.t) ≠ 0} := by
  intro x hx y hy he
  obtain ⟨⟨q,t⟩,w⟩ := (Prod.mk.inj he).imp Prod.mk.inj id
  have eq : x.toRingHom.comp u = y.toRingHom.comp u := congrArg Sol.toRingHom q
  have m : B.x.pt (oldPoint B f p.square.right x) = B.x.pt (oldPoint B f p.square.right y) := by
    apply Sol.ext
    intro r
    change (x.toRingHom.comp (v.comp B.x.ψ)) r = (y.toRingHom.comp (v.comp B.x.ψ)) r
    rw [← p.square.comm,← RingHom.comp_assoc,eq,RingHom.comp_assoc]
  have ex := B.independent (show oldPoint B f p.square.right x ∈ {p | p B.t ≠ 0} from hx)
    (show oldPoint B f p.square.right y ∈ {p | p B.t ≠ 0} from hy) (Prod.ext (Prod.ext m t) w)
  have ev : x.toRingHom.comp v = y.toRingHom.comp v := congrArg Sol.toRingHom ex
  exact Sol.equivAlgHom.injective
    ((p.universal _ _ ⟨fun c => (congrArg x (p.square.left c)).trans (x.commutes _),
      fun c => (congrArg x (p.square.right c)).trans (x.commutes _),
      show (x.toRingHom.comp u).comp f.ψ = (x.toRingHom.comp v).comp B.x.ψ by
        rw [RingHom.comp_assoc,RingHom.comp_assoc,p.square.comm]⟩).unique
      ⟨rfl,rfl⟩ ⟨eq.symm,ev.symm⟩)

variable (C : FreeBase (hallChart T) α)

structure Cartesian (d : Hom C.Y.H B.Y.H) (a : Pass C.star.U.H B.star.U.H) : Prop where
  square : Pull f B.x le_rfl f.le C.x.ψ d.ψ
  time : d.ψ B.t = C.t
  free : ∀ i, d.ψ (B.k i) = C.k i
  onOpen : B.star.loc.comp a.toHom = d.comp C.star.loc

include p in
private lemma make_square (hf : f.ψ.Etale) (ev : v.Etale) :
    ∃ (C : FreeBase (hallChart T) α) (d : Hom C.Y.H B.Y.H) (a : Pass C.star.U.H B.star.U.H),
      B.Cartesian f C d a := by
  let z := splice (v ∘ B.ξ) (v B.t)
  have c : Charted T.E z := by
    convert B.lift_chart f v p.square.right ev using 2
    funext i
    cases i <;> rfl
  let X := Sol (algebraMap T.E ℂ) R
  let ut : T.A →ₐ[T.E] R := ⟨u,p.square.left⟩
  let F : X → (T.Pt × ℂ) × (α → ℂ) := fun x => ((x.comp ut,x (v B.t)),x ∘ (v ∘ B.k))
  have m (A : Type) [Var A] (x : A → X) (r : ∀ y, Morph (fun i => x i y)) : Morph (F ∘ x) :=
    ((into_hall T (fun _ => r _)).prodMk (r _)).prodMk (morph_pi_iff.mpr fun _ => r _)
  have : _root_.AlgebraicGeometry.Smooth (model ((T.Pt × ℂ) × (α → ℂ))).π :=
    smooth_prod (smooth_prod inferInstance smooth_complex) (smooth_pi fun _ => smooth_complex)
  obtain ⟨j,_⟩ := B.reach_change f p hf 1 one_ne_zero
  have conn := c.connect none (T.a.comp j) (B.dim_change f hf) F m (B.indep_change f p)
  have := c.smooth
  let Y := house R conn
  have ne : v B.t ≠ 0 := by
    obtain ⟨x,hx⟩ := (c.dense none).nonempty
    exact fun h => hx ((congrArg x h).trans (map_zero _))
  obtain ⟨w⟩ := AffineChart.away (X := Y) ne
  let C : FreeBase (hallChart T) α := {
    Y := Y
    x := AffineChart.hom ut
    ι := B.ι
    ξ := v ∘ B.ξ
    t := v B.t
    chart := c
    reach := by
      intro g ng
      obtain ⟨d,h,t,n⟩ := B.reach_change f p hf g ng
      exact ⟨AffineChart.hom d,Hom.ext h,t,n⟩
    star := w
    k := v ∘ B.k
    independent := B.indep_change f p
    dim := B.dim_change f hf }
  let d : Hom C.Y.H B.Y.H := ⟨v,f.le,p.square.right⟩
  obtain ⟨a,ha⟩ := B.star.factor (d.comp C.star.loc) C.star.inlet.unit
  obtain ⟨b,rfl⟩ := a.exists_pass
  exact ⟨C,d,b,p,rfl,fun _ => rfl,ha⟩

theorem cartesian (hf : f.ψ.Etale) :
    ∃ (C : FreeBase (hallChart T) α) (d : Hom C.Y.H B.Y.H) (a : Pass C.star.U.H B.star.U.H),
      B.Cartesian f C d a := by
  obtain ⟨R,_,_,u,v,p,e⟩ := Pull.exists_etale f hf B.x le_rfl f.le
  exact B.make_square f p hf e

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.cartesian
