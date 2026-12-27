import JSP1045.PrymCollapse

noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open MvPolynomial Function

variable {H : Hall} {α : Type} [Finite α]
    {B B' : FreeBase (hallChart H) α}

theorem PolynomialBase.collapsible (h : B.PolynomialBase) (inj : Injective H.a.toRingHom) :
    B.Collapsible := by
  intro a σ ht ha
  have : Infinite H.A := Infinite.of_injective _ (algebraMap ℚ H.A).injective
  obtain ⟨p,hp⟩ := (show Surjective B.coords from h) a
  have nz : p ≠ 0 := fun he => ha (by rw [← hp,he,map_zero,map_zero])
  obtain ⟨q,n,c,hq,ne⟩ := split_time p nz
  have pc : eval (splice c 0) p ≠ 0 := by
    cases n with
    | zero => simpa [hq] using ne
    | succ n =>
      exfalso
      apply ha
      rw [← hp,hq,map_mul,map_pow,show B.coords (X none) = B.t from eval₂Hom_X' ..,
        map_mul,map_pow,ht,zero_pow (by omega),zero_mul]
  let := GeometricPeriods.Tin.of_prerequisites
  obtain ⟨K,v,hv,pv⟩ := Pass.inlet _ ((map_ne_zero_iff H.a.toRingHom inj).mpr pc)
  obtain ⟨J,w,pw,lw,⟨F⟩⟩ := free_at K α
  let u := v.comp w
  let G := F.tilt (u.ψ ∘ c)
  have u0 : IsUnit (u.ψ (eval (splice c 0) p)) := hv.unit.map w.ψ
  obtain ⟨C,l,hl,cx,ct,ck⟩ := G.restrict (G.special u p) (F.face u c p u0)
  obtain ⟨d,g,e⟩ := h.radial G u
  refine ⟨J,u,C,d.comp l,hv.principal.comp pw,pv.comp lw,⟨?_,?_,?_⟩,?_,?_⟩
  · rw [cx,← Hom.comp_assoc,g.base,Hom.comp_assoc]
  · rw [Hom.comp_ψ,RingHom.comp_apply,g.time,ct]
  · intro i
    rw [Hom.comp_ψ,RingHom.comp_apply,g.free,ck]
    rfl
  · rw [← hp,Hom.comp_ψ,RingHom.comp_apply,e]
    exact hl.unit


  intro T x y zx zy same
  have b : (x.ψ.comp l.ψ).comp F.x.ψ = (y.ψ.comp l.ψ).comp F.x.ψ := by
    rw [cx] at same
    exact congrArg Hom.ψ same
  have co : (x.ψ.comp l.ψ).comp (F.x.ψ.comp u.ψ) =
      (y.ψ.comp l.ψ).comp (F.x.ψ.comp u.ψ) := by
    exact RingHom.ext fun i => RingHom.congr_fun b (u.ψ i)
  let X : F.Y.A →+* T.A := x.ψ.comp l.ψ
  let Y : F.Y.A →+* T.A := y.ψ.comp l.ψ
  have eq : X ∘ splice G.k G.t = Y ∘ splice G.k G.t := by
    funext i
    have xx : X F.t = 0 := (congrArg x.ψ ct).symm.trans zx
    have yy : Y F.t = 0 := (congrArg y.ψ ct).symm.trans zy
    cases i with
    | none => exact xx.trans yy.symm
    | some i =>
      change X (F.x.ψ (u.ψ (c i)) + F.t * F.k i) =
        Y (F.x.ψ (u.ψ (c i)) + F.t * F.k i)
      rw [map_add,map_mul,xx,zero_mul,add_zero,map_add,map_mul,yy,zero_mul,add_zero]
      exact RingHom.congr_fun b _
  apply Hom.ext
  apply RingHom.ext
  intro r
  obtain ⟨w,rfl⟩ := (show Surjective B.coords from h) r
  change (x.ψ.comp l.ψ) (d.ψ (B.coords w)) = (y.ψ.comp l.ψ) (d.ψ (B.coords w))
  rw [e,special,map_eval₂Hom,map_eval₂Hom]
  exact eval₂Hom_congr co eq rfl

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.PolynomialBase.collapsible
