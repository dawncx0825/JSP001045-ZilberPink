import OAI.AlgebraicGeometry.ZilberPink.AG.Scalar
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.FiniteType
import JSP1045.PrymFace
import OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodBase.Bases
import JSP1045.PrymDivRadial
import JSP1045.PrymShrink
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Shrinking
import JSP1045.PrymClock

/-! An affine chart separated by its coordinates in characteristic zero
has a rational inverse. We give the inverse on a single principal open,
allowing an arbitrary further nonvanishing restriction in the source. -/
noncomputable section
namespace JSP1045.Prym.FractionChart
open OAI.NumberTheory.Transcendence Function

variable {E R A L : Type} [Field E] [Field L] [IsAlgClosed L] [CharZero L] [Algebra E L]
    [CommRing R] [IsDomain R] [Algebra E R]
    [CommRing A] [Algebra E A]
    (f : R →ₐ[E] A) (x : A →ₐ[E] L)

lemma numerator (sep : ∀ p q : A →ₐ[E] L, p.comp f = q.comp f → p = q) (a : A) :
    ∃ u v : R, v ≠ 0 ∧ x (f u) = x a * x (f v) := by
  let e := x.comp f
  let K := IntermediateField.adjoin E (Set.range e)
  have ha : x a ∈ K := by
    apply (Fields.fixed_iff_mem K (x a)).mp
    intro σ
    have h : (σ.restrictScalars E).toAlgHom.comp x = x := by
      apply sep
      apply AlgHom.ext
      intro r
      let v : K := ⟨e r,IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩
      exact σ.commutes v
    exact DFunLike.congr_fun h a
  by_cases hz : x a = 0
  · exact ⟨0,1,one_ne_zero,by simp [hz]⟩
  have le : Algebra.adjoin E (Set.range e) ≤ e.range := Algebra.adjoin_le fun _ h => h
  obtain ⟨r,hr,s,hs,h⟩ := IntermediateField.mem_adjoin_iff_div.mp ha
  have ns : s ≠ 0 := by rintro rfl; simp [hz] at h
  obtain ⟨u,rfl⟩ := le hr
  obtain ⟨v,rfl⟩ := le hs
  exact ⟨u,v,fun hv => ns (hv ▸ map_zero e),((eq_div_iff ns).mp h).symm⟩

omit [IsAlgClosed L] [CharZero L] in
private theorem restrict_range {d : R} (hd : d ≠ 0) (inj : Injective f) (ix : Injective x)
    (S : Type) [CommRing S] [Algebra R S] [IsLocalization.Away d S] [Algebra E S]
    [IsScalarTower E R S] {s : Set A} (gen : Algebra.adjoin E s = ⊤)
    (ok : ∀ a ∈ s, ∃ u v : R, IsUnit (algebraMap R S v) ∧ x (f u) = x a * x (f v)) :
    ∃ j : A →ₐ[E] S, ∀ r, j (f r) = algebraMap R S r := by
  let e := x.comp f
  have ie : Injective e := ix.comp inj
  have hu (y : Submonoid.powers d) : IsUnit (e y.val) := by
    obtain ⟨_,n,rfl⟩ := y
    exact ((map_ne_zero_iff e ie).mpr (pow_ne_zero n hd)).isUnit
  let g : S →ₐ[E] L := IsLocalization.liftAlgHom hu
  have ge (r : R) : g (algebraMap R S r) = e r := IsLocalization.lift_eq hu r
  have hg : Injective g := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    intro a b
    refine ⟨fun t => ?_,fun t => congrArg _ (ie t)⟩
    change e a = e b
    rw [← ge,← ge,t]
  have all : ⊤ ≤ g.range.comap x := by
    rw [← gen,Algebra.adjoin_le_iff]
    intro a ha
    obtain ⟨u,v,hv,t⟩ := ok a ha
    obtain ⟨z,hz⟩ := (show algebraMap R S v ∣ algebraMap R S u from hv.dvd)
    refine ⟨z,mul_right_cancel₀ ((hv.map g).ne_zero) ?_⟩
    change g z * g (algebraMap R S v) = x a * g (algebraMap R S v)
    rw [mul_comm,← map_mul,← hz,ge,ge]
    exact t
  let b := x.codRestrict g.range (fun a => all (Algebra.mem_top))
  let p := AlgEquiv.ofInjective g hg
  refine ⟨p.symm.toAlgHom.comp b,fun r => p.injective ?_⟩
  change p (p.symm (b (f r))) = _
  rw [p.apply_symm_apply]
  exact Subtype.ext (ge r).symm

theorem inverse [Algebra.FiniteType E A] (inj : Injective f) (ix : Injective x)
    (sep : ∀ p q : A →ₐ[E] L, p.comp f = q.comp f → p = q)
    (a : A) (ha : a ≠ 0) :
    ∃ d : R, d ≠ 0 ∧ ∀ (T : Type) [CommRing T] (p : R →+* T), IsUnit (p d) →
      ∃ j : A →+* T, (∀ r, j (f r) = p r) ∧ IsUnit (j a) := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := E) (A := A)
  choose u v nv e using numerator f x sep
  have ne : u a ≠ 0 := by
    have h := mul_ne_zero ((map_ne_zero_iff x ix).mpr ha)
      ((map_ne_zero_iff (x.comp f) (ix.comp inj)).mpr (nv a))
    exact fun z => h ((e a).symm.trans (by rw [z,map_zero,map_zero]))
  let d := u a * ∏ i ∈ s, v i
  have hd : d ≠ 0 := mul_ne_zero ne (Finset.prod_ne_zero_iff.mpr fun i _ => nv i)
  have hd' : IsUnit (algebraMap R (Localization.Away d) d) :=
    IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨g,hg⟩ := restrict_range f x hd inj ix (Localization.Away d) hs (fun i hi =>
    ⟨u i,v i,isUnit_of_dvd_unit (map_dvd _ (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem v hi) _)) hd',e i⟩)
  refine ⟨d,hd,fun T _ p h => ?_⟩
  let j := (IsLocalization.Away.lift d h).comp g.toRingHom
  have hj (r) : j (f r) = p r := by
    change IsLocalization.Away.lift d h (g (f r)) = p r
    rw [hg,IsLocalization.Away.lift_eq]
  have eq : f (u a) = a * f (v a) := ix (by rw [map_mul];exact e _)
  refine ⟨j,hj,isUnit_of_dvd_unit (show j a ∣ p (u a) from ?_)
    (isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right _ _)) h)⟩
  rw [← hj,eq,map_mul]
  exact dvd_mul_right _ _

end JSP1045.Prym.FractionChart
#print axioms JSP1045.Prym.FractionChart.inverse
end

/-! The interior coordinate projection over the fixed coefficient base
is birational. The target principal open can be required to land in
any prescribed nonempty principal open of the old star. -/
noncomputable section
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink AG Jacobi Transport
open MvPolynomial Set Function

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S : AffineChart E} {α : Type} [Finite α] (B : FreeBase S α)

def plain (p : B.star.U.Pt) : (S.Pt × ℂ) × (α → ℂ) :=
  let y := B.star.loc.pt p
  ((B.x.pt y,y B.t),y ∘ B.k)

lemma plain_open : OpenImm B.plain := by
  have : _root_.AlgebraicGeometry.Smooth (model ((S.Pt × ℂ) × (α → ℂ))).π :=
    smooth_prod (smooth_prod inferInstance smooth_complex) (smooth_pi fun _ => smooth_complex)
  refine Charted.interior (Y := B.Y) B.chart _ B.star B.dim
    (fun y => ((B.x.pt y,y B.t),y ∘ B.k)) ?_ B.independent
  intro X v f m
  exact ((into_hall S.H (fun _ => m _)).prodMk (m _)).prodMk
    (morph_pi_iff.mpr fun _ => m _)

abbrev Pol (S : AffineChart E) (α : Type) := MvPolynomial (Option α) S.A
def scalar (p : Pol S α) (z : (S.Pt × ℂ) × (α → ℂ)) :=
  eval₂Hom z.1.1.toRingHom (splice z.2 z.1.2) p

lemma scalar_morph (p : Pol S α) : Morph (scalar p) := by
  unfold scalar
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval₂Hom_C]
    exact (morph_hall S.H c).comp (morph_fst.comp morph_fst)
  | add p q hp hq =>
    simp only [map_add]
    exact Morph.add hp hq
  | mul_X p i hp =>
    simp only [map_mul,eval₂Hom_X']
    refine Morph.mul hp ?_
    cases i with
    | none => exact morph_snd.comp morph_fst
    | some i => exact (morph_apply i).comp morph_snd

def coord : Pol S α →ₐ[E] B.star.U.A :=
  aevalTower (AffineChart.algHom (B.x.comp B.star.loc))
    (B.star.loc.ψ ∘ splice B.k B.t)

lemma scalar_coord (x : B.star.U.Pt) (p : Pol S α) :
    scalar p (B.plain x) = x (B.coord p) := by
  change _ = x.toRingHom (eval₂Hom (B.star.loc.ψ.comp B.x.ψ)
    (B.star.loc.ψ ∘ splice B.k B.t) p)
  rw [map_eval₂Hom]
  refine eval₂Hom_congr rfl ?_ rfl
  funext i
  cases i <;> rfl

theorem coord_inj : Injective B.coord := by
  have : _root_.AlgebraicGeometry.Smooth (model ((S.Pt × ℂ) × (α → ℂ))).π :=
    smooth_prod (smooth_prod inferInstance smooth_complex) (smooth_pi fun _ => smooth_complex)
  have full := (zi_univ_of_smooth this).subset_zcl_inter B.plain_open.zo_range
    (by rw [univ_inter]; exact range_nonempty _)
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  have zero (z : (S.Pt × ℂ) × (α → ℂ)) : scalar p z = 0 := by
    apply zcl_minimal _ (zc_singleton.preimage (scalar_morph p)) (full (mem_univ z))
    rintro _ ⟨_,x,rfl⟩
    exact (B.scalar_coord x p).trans (by rw [hp,map_zero])
  have h (x : S.Pt) : MvPolynomial.map x.toRingHom p = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_zero (MvPolynomial.eval z),← eval₂_eq_eval_map]
    have eq : splice (z ∘ some) (z none) = z := by funext i;cases i <;> rfl
    exact eq ▸ (show eval₂ x.toRingHom (splice (z ∘ some) (z none)) p = 0 from
      zero ((x,z none),z ∘ some))
  apply MvPolynomial.ext
  intro i
  apply ext_hall S.H
  intro x
  exact (coeff_map x.toRingHom p i).symm.trans
    ((congrArg (fun p : MvPolynomial (Option α) ℂ => p.coeff i) (h x)).trans (by simp))

lemma coord_separates (p q : B.star.U.A →ₐ[E] ℂ) (e : p.comp B.coord = q.comp B.coord) :
    p = q := by
  apply Sol.equivAlgHom.symm.injective
  apply B.plain_open.imm.injective
  have hs (a : S.A) := DFunLike.congr_fun e (C a)
  have ht (i : Option α) := DFunLike.congr_fun e (X i)
  simp only [coord,AlgHom.comp_apply,aevalTower_C,aevalTower_X] at hs ht
  exact Prod.ext (Prod.ext (Sol.ext hs) (ht none)) (funext fun i => ht (some i))

theorem chart_inverse (a : B.star.U.A) (ha : a ≠ 0) :
    ∃ d : Pol S α, d ≠ 0 ∧ ∀ (T : Type) [CommRing T] (p : Pol S α →+* T),
      IsUnit (p d) → ∃ j : B.star.U.A →+* T, (∀ r, j (B.coord r) = p r) ∧ IsUnit (j a) := by
  let := GeometricPeriods.Air.of_prerequisites
  obtain ⟨s,hs⟩ := GeometricPeriods.Air.exists_generic B.star.U.H
  have : Algebra.FiniteType E B.star.U.A := inferInstance
  exact FractionChart.inverse B.coord (Sol.equivAlgHom (B.star.U.H.loc s)) B.coord_inj hs
    B.coord_separates a ha

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.chart_inverse
end

/-! Reparameterize by k ↦ c + t k, where c is a nonzero direction for
the leading coefficient. Time and the étale chart do not change. -/
noncomputable section
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink AG Jacobi Transport
open MvPolynomial Function

variable {H J : Hall} {α : Type} [Finite α]
    (B : FreeBase (hallChart J) α)

def tilt (c : α → J.A) : FreeBase (hallChart J) α where
  toCurveInduction := B.toCurveInduction
  k i := B.x.ψ (c i) + B.t * B.k i
  independent := by
    intro x hx y hy h
    obtain ⟨v,w⟩ := Prod.mk.inj h
    obtain ⟨z,t⟩ := Prod.mk.inj v
    refine B.independent hx hy (Prod.ext v (funext fun i => ?_))
    have e : x (B.x.ψ (c i)) = y (B.x.ψ (c i)) := DFunLike.congr_fun z _
    have a := congrFun w i
    simp only [comp_apply,map_add,map_mul,e,t] at a
    exact mul_left_cancel₀ (show y B.t ≠ 0 from hy) (add_left_cancel a)
  dim := B.dim

def special (u : Pass J H) : MvPolynomial (Option α) H.A →+* B.Y.A :=
  eval₂Hom (B.x.ψ.comp u.ψ) (splice B.k B.t)

def punctured (u : Pass J H) : MvPolynomial (Option α) H.A →+* B.star.U.A :=
  B.star.loc.ψ.comp (B.special u)

lemma face (u : Pass J H) (c : α → H.A) (p : MvPolynomial (Option α) H.A)
    (hp : IsUnit (u.ψ (eval (splice c 0) p))) (j : Hom J B.Y.H) (hj : j.ψ B.t = 0) :
    IsUnit (j.ψ ((B.tilt (u.ψ ∘ c)).special u p)) := by
  let f := j.ψ.comp (B.x.ψ.comp u.ψ)
  have e (i : Option α) :
      j.ψ (splice (B.tilt (u.ψ ∘ c)).k B.t i) = f (splice c 0 i) := by
    cases i with
    | none => exact hj.trans (map_zero f).symm
    | some i =>
      change j.ψ (B.x.ψ (u.ψ (c i)) + B.t * B.k i) = _
      rw [map_add,map_mul,hj,zero_mul,add_zero]
      rfl
  have w := (hp.map B.x.ψ).map j.ψ
  change IsUnit (f (eval (splice c 0) p)) at w
  rw [eval_change] at w
  change IsUnit (j.ψ (eval₂Hom (B.x.ψ.comp u.ψ) (splice (B.tilt (u.ψ ∘ c)).k B.t) p))
  rw [map_eval₂Hom,funext e]
  exact w

include B in
lemma avoid (u : Pass J H) (c : α → H.A) (p : MvPolynomial (Option α) H.A)
    (hp : IsUnit (u.ψ (eval (splice c 0) p))) (n : ℕ) :
    ∃ C : FreeBase (hallChart J) α, IsUnit (C.punctured u (X none ^ n * p)) := by
  let D := B.tilt (u.ψ ∘ c)
  obtain ⟨C,l,hl,cx,ct,ck⟩ := D.restrict (D.special u p) (B.face u c p hp)
  have e : C.special u p = l.ψ (D.special u p) := by
    unfold special
    rw [map_eval₂Hom,cx,ct,ck]
    refine eval₂Hom_congr rfl ?_ rfl
    funext i
    cases i <;> rfl
  refine ⟨C,?_⟩
  rw [map_mul,map_pow]
  have xt : C.punctured u (X none) = C.star.loc.ψ C.t := by
    rw [punctured,RingHom.comp_apply,special,eval₂Hom_X']
    rfl
  rw [xt]
  have ok : IsUnit (C.special u p) := e.symm ▸ hl.unit
  exact (C.star.inlet.unit.pow n).mul (ok.map C.star.loc.ψ)

variable (H) in
theorem radial (inj : Injective H.a.toRingHom)
    (d : MvPolynomial (Option α) H.A) (hd : d ≠ 0) :
    ∃ (J : Hall) (u : Pass J H) (C : FreeBase (hallChart J) α),
      u.Principal ∧ u.Pointed ∧ IsUnit (C.punctured u d) := by
  let := GeometricPeriods.Tin.of_prerequisites
  have : Infinite H.A := Infinite.of_injective _ (algebraMap ℚ H.A).injective
  obtain ⟨p,n,c,rfl,ne⟩ := split_time d hd
  obtain ⟨K,v,hv,pv⟩ := Pass.inlet _ ((map_ne_zero_iff H.a.toRingHom inj).mpr ne)
  obtain ⟨J,w,pw,lw,⟨F⟩⟩ := free_at K α
  obtain ⟨C,a⟩ := F.avoid (v.comp w) c p (hv.unit.map w.ψ) n
  exact ⟨J,v.comp w,C,hv.principal.comp pw,pv.comp lw,a⟩

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.radial
end

/-! Avoid an arbitrary closed condition on the old interior by passing
to a new star. The projection, time and branch parameters agree exactly. -/
noncomputable section
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink AG Jacobi Transport
open MvPolynomial Function

variable {H J : Hall} {α : Type} [Finite α]
    (B : FreeBase (hallChart H) α) (C : FreeBase (hallChart J) α)

structure Slide (u : Pass J H) (p : Pass C.star.U.H B.star.U.H) : Prop where
  base : (B.x.comp B.star.loc).comp p.toHom = u.toHom.comp (C.x.comp C.star.loc)
  time : p.ψ B.time = C.time
  free : ∀ i, p.ψ (B.star.loc.ψ (B.k i)) = C.star.loc.ψ (C.k i)

lemma Slide.branch {B : FreeBase (hallChart H) α} {C : FreeBase (hallChart J) α} {u : Pass J H} {p : Pass C.star.U.H B.star.U.H}
    (a : Slide (α := α) B C u p) (c h : α → H.A) (i : α) :
    p.ψ (B.star.loc.ψ (B.branch c h i)) =
      C.star.loc.ψ (C.branch (u.ψ ∘ c) (u.ψ ∘ h) i) := by
  have b (r : H.A) : p.ψ (B.star.loc.ψ (B.x.ψ r)) = C.star.loc.ψ (C.x.ψ (u.ψ r)) :=
    DFunLike.congr_fun (congrArg Hom.ψ a.base) r
  have t : p.ψ (B.star.loc.ψ B.t) = C.star.loc.ψ C.t := a.time
  simp only [FreeBase.branch,comp_apply,map_sub,map_pow,map_mul,b,t,a.free]

theorem slide (inj : Injective H.a.toRingHom)
    (r : B.star.U.A) (hr : r ≠ 0) :
    ∃ (J : Hall) (u : Pass J H) (C : FreeBase (hallChart J) α)
      (p : Pass C.star.U.H B.star.U.H), u.Principal ∧ u.Pointed ∧
        B.Slide C u p ∧ IsUnit (p.ψ r) := by
  obtain ⟨d,hd,inv⟩ := B.chart_inverse r hr
  obtain ⟨J,u,C,op,pt,hu⟩ := radial H inj d hd
  obtain ⟨j,hj,unit⟩ := inv C.star.U.A (C.punctured u) hu
  have b (a : H.A) : j (B.star.loc.ψ (B.x.ψ a)) = C.star.loc.ψ (C.x.ψ (u.ψ a)) := by
    have h := hj (MvPolynomial.C a)
    rw [coord,aevalTower_C,punctured,RingHom.comp_apply,special,eval₂Hom_C] at h
    exact h
  have tk (i : Option α) :
      j (B.star.loc.ψ (splice B.k B.t i)) = C.star.loc.ψ (splice C.k C.t i) := by
    have h := hj (X i)
    rw [coord,aevalTower_X,punctured,RingHom.comp_apply,special,eval₂Hom_X'] at h
    exact h
  let g : Hom C.star.U.H B.star.U.H :=
    ⟨j,u.le,fun e => by
      have h := b (algebraMap H.E H.A e)
      change j ((B.x.comp B.star.loc).ψ (algebraMap H.E H.A e)) =
        (u.toHom.comp (C.x.comp C.star.loc)).ψ (algebraMap H.E H.A e) at h
      rw [Hom.comm,Hom.comm] at h
      exact h⟩
  obtain ⟨p,e⟩ := g.exists_pass
  change p.toHom = g at e
  refine ⟨J,u,C,p,op,pt,?_,?_⟩
  · constructor
    · rw [e]
      exact Hom.ext (RingHom.ext b)
    · rw [e]
      exact tk none
    · intro i
      rw [e]
      exact tk (some i)
  · rw [e]
    exact unit

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.slide
