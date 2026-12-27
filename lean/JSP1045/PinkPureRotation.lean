import OAI.NumberTheory.Transcendence.Geo.An.Noetherian
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Extraction of constant terms in a rotation-stable ideal.
For every positive order we only need one rotation not fixing that order.
Krull intersection takes the place of infinite averaging. -/
noncomputable section
namespace JSP1045.PinkBridge.Rotation
open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {J : Ideal R} {z c : R}

theorem closed (hz : z ∈ maximalIdeal R)
    (h : ∀ n : ℕ, ∃ a : R, c - z^n * a ∈ J) : c ∈ J := by
  let M := R ⧸ J
  have ne : maximalIdeal R ≠ ⊤ := (maximalIdeal.isMaximal R).ne_top
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← Submodule.mem_bot (R := R),
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (M := M) ne,Submodule.mem_iInf]
  intro n
  obtain ⟨a,ha⟩ := h n
  rw [Ideal.Quotient.eq.mpr ha]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hz n)
    (show Ideal.Quotient.mk J a ∈ (⊤ : Submodule R M) from Submodule.mem_top)

theorem constant (hz : z ∈ maximalIdeal R) (hc : ∃ a : R, c - z * a ∈ J)
    (rot : ∀ n : ℕ, 0 < n → ∃ (r : R →+* R) (u : R),
      r z = u * z ∧ IsUnit (u^n - 1) ∧ r c = c ∧ (∀ f ∈ J, r f ∈ J) ∧
      ∀ a, z ∣ r a - a) : c ∈ J := by
  apply closed hz
  intro n
  induction n with
  | zero => exact ⟨c,by simp⟩
  | succ n ih =>
    by_cases e : n = 0
    · simpa [e] using hc
    obtain ⟨a,h⟩ := ih
    obtain ⟨r,u,d,b,l,g,t⟩ := rot n (Nat.pos_of_ne_zero e)
    obtain ⟨v,hv⟩ := b.exists_left_inv
    obtain ⟨w,hw⟩ := t a
    have p := J.mul_mem_left v (J.sub_mem (J.mul_mem_left (u^n) h) (g _ h))
    rw [map_sub,map_mul,map_pow,l,d,sub_eq_iff_eq_add.mp hw] at p
    refine ⟨-(v * u^n * w),?_⟩
    convert p using 1
    linear_combination -c * hv

end JSP1045.PinkBridge.Rotation
#print axioms JSP1045.PinkBridge.Rotation.constant

end

/-! Independent rational translations in logarithmic coordinates become
torsion rotations in cusp coordinates. We express the operation including
the zero multiplier as substitution on holomorphic germs. -/
noncomputable section
namespace JSP1045.PinkBridge.Rotation
open OAI.NumberTheory.Transcendence Analytic HolRing HolOs

def turn (a : ℚ) := Complex.exp (2 * Real.pi * Complex.I * a)

lemma turn_order (n : ℕ) (hn : 0 < n) : ∃ a, (turn a)^n ≠ 1 := by
  refine ⟨((n+1 : ℕ) : ℚ)⁻¹,?_⟩
  rw [turn,Rat.cast_inv,Rat.cast_natCast,← div_eq_mul_inv]
  exact (Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero n)).pow_ne_one_of_pos_of_lt
    hn.ne' (Nat.lt_succ_self _)

@[simp] lemma turn_zero : turn 0 = 1 := by simp [turn]
lemma turn_add (a b) : turn (a+b) = turn a * turn b := by
  rw [turn,Rat.cast_add,mul_add,Complex.exp_add]
  rfl
lemma turn_ne (a) : turn a ≠ 0 := Complex.exp_ne_zero _

variable {ι : Type} [Fintype ι] (x d e : ι → ℂ)

def dil (y : ι → ℂ) (i : ι) : ℂ := d i * (y i - x i) + x i

@[simp] lemma dil_self : dil x d x = x := funext fun i => by simp [dil]
lemma dil_hol : HolAt (dil x d) x :=
  regAt_pi.mpr fun i => (regAt_const.mul ((regAt_apply i).sub regAt_const)).add regAt_const

def scale : Hom (HolOs x) (HolOs x) := pull' (dil x d) (dil_hol x d) (dil_self x d)

lemma scale_germ {f : (ι → ℂ) → ℂ} (h : HolAt f x) :
    scale x d (holGerm x f) = holGerm x (f ∘ dil x d) := pull'_holGerm _ _ _ h

abbrev C (z : ℂ) : HolOs x := algebraMap ℂ (HolOs x) z

lemma scale_coord (i : ι) : scale x d (coord x i) =
    C x (d i) * (coord x i - C x (x i)) + C x (x i) := by
  rw [coord,scale_germ x d (regAt_apply i)]
  change holGerm x (fun y => d i * (y i - x i) + x i) = _
  rw [holGerm_add (regAt_const.mul ((regAt_apply i).sub regAt_const)) regAt_const,
    holGerm_mul regAt_const ((regAt_apply i).sub regAt_const),
    holGerm_sub (regAt_apply i) regAt_const,holGerm_const,holGerm_const]

lemma scale_mul (f : HolOs x) :
    scale x d (scale x e f) = scale x (d * e) f := by
  rw [← holGerm_rep f, scale_germ _ _ f.holAt_rep,
    scale_germ _ _ ((show HolAt f.rep (dil x e x) by simpa using f.holAt_rep).comp
      (dil_hol x e)),scale_germ _ _ f.holAt_rep]
  refine congrArg (holGerm x) (funext fun y => congrArg f.rep (funext fun i => ?_))
  simp only [dil,Pi.mul_apply]
  ring

lemma scale_one (f : HolOs x) : scale x 1 f = f := by
  rw [← holGerm_rep f, scale_germ _ _ f.holAt_rep]
  have : dil x 1 = id := funext fun y => funext fun i => by simp [dil]
  rw [this, Function.comp_id]

lemma scale_zero (f : HolOs x) : scale x 0 f = C x (value f) := by
  rw [← holGerm_rep f, scale_germ _ _ f.holAt_rep,holGerm_rep]
  have : dil x 0 = fun _ => x := funext fun y => funext fun i => by simp [dil]
  rw [this, Function.comp_def,rep_self,holGerm_const]

variable [DecidableEq ι] (i : ι)
def factor (w : ℂ) (j : ι) := if j = i then w else 1

lemma div_scale {i : ι} (hi : x i = 0) (w : ℂ) (f : HolOs x) :
    coord x i ∣ scale x (factor i w) f - f := by
  rw [← Ideal.mem_span_singleton,← op_coord_rep f,Hom.map_op]
  apply op_sub_mem
  intro j
  rw [scale_coord]
  by_cases h : j = i
  · subst j
    simp only [hi,C,map_zero,sub_zero,add_zero]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.subset_span (by simp))
  simp [factor,h,C]

end JSP1045.PinkBridge.Rotation
#print axioms JSP1045.PinkBridge.Rotation.div_scale

end

/-! An ideal invariant under all rational rotations and saturated by
the product of the rotated coordinates has zero restriction to the
transverse slice, unless it is the entire local ring. -/
noncomputable section
namespace JSP1045.PinkBridge.Rotation
open OAI.NumberTheory.Transcendence Analytic HolRing HolOs IsLocalRing

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → ℂ}
  {b : Finset ι} {J : Ideal (HolOs x)}

structure Invariant (b : Finset ι) (J : Ideal (HolOs x)) : Prop where
  centered : ∀ i ∈ b, x i = 0
  stable : ∀ i ∈ b, ∀ a : ℚ, ∀ h ∈ J, scale x (factor i (turn a)) h ∈ J
  sat : ∀ i ∈ b, ∀ h, coord x i * h ∈ J → h ∈ J

variable (s : Invariant b J)
include s

lemma Invariant.project {i} (hi : i ∈ b) {f} (hf : f ∈ J) :
    scale x (factor i 0) f ∈ J := by
  have e := s.centered _ hi
  have m : coord x i ∈ maximalIdeal (HolOs x) :=
    (HolRing.mem_maximalIdeal_iff _).mpr ((value_coord _).trans e)
  apply constant m
  · obtain ⟨a,ha⟩ := div_scale x e 0 f
    exact ⟨a,by rw [← ha,sub_sub_cancel]; exact hf⟩
  intro n hn
  obtain ⟨a,ha⟩ := turn_order n hn
  let r := scale x (factor i (turn a))
  refine ⟨r.toAlgHom.toRingHom,C x (turn a),?_,?_,?_,s.stable _ hi a,
    div_scale x e (turn a)⟩
  · change r (coord x i) = _
    simp [r,scale_coord,e,C,factor]
  · unfold C
    rw [← map_pow,← map_one (algebraMap ℂ (HolOs x)),← map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha)).map _
  · change scale x (factor i (turn a)) _ = _
    rw [scale_mul]
    have t : factor i (turn a) * factor i 0 = factor i 0 := funext fun j => by
      by_cases h : j = i <;> simp [factor,h]
    rw [t]

lemma Invariant.diff {i} (hi : i ∈ b) {f} (hf : f ∈ J) :
    ∃ a ∈ J, scale x (factor i 0) f - f = coord x i * a := by
  obtain ⟨a,e⟩ := div_scale x (s.centered _ hi) 0 f
  exact ⟨a,s.sat i hi a (e ▸ J.sub_mem (s.project hi hf) hf),e⟩

def mask (b : Finset ι) (i : ι) : ℂ := if i ∈ b then 1 else 0
def vanish (b : Finset ι) (i : ι) : ℂ := if i ∈ b then 0 else 1

lemma Invariant.truncate {n : ℕ}
    (step : ∀ f ∈ J, scale x (mask b) f ∈ maximalIdeal (HolOs x) ^ n)
    (t : Finset ι) (sub : t ⊆ b) (f) (hf : f ∈ J) :
    scale x (vanish t) f ∈ J ∧
    scale x (mask b) (scale x (vanish t) f) - scale x (mask b) f ∈
      maximalIdeal (HolOs x) ^ (n+1) := by
  induction t using Finset.induction_on with
  | empty =>
    have : vanish (∅ : Finset ι) = 1 := funext fun i => by simp [vanish]
    simp [this,scale_one,hf]
  | @insert i t hi ih =>
    have hb : i ∈ b := sub (Finset.mem_insert_self ..)
    obtain ⟨a,m⟩ := ih ((Finset.subset_insert i t).trans sub)
    have h : vanish (insert i t) = factor i 0 * vanish t := funext fun j => by
      by_cases e : j = i <;> simp [factor,vanish,e]
    rw [h,← scale_mul]
    refine ⟨s.project hb a,?_⟩
    obtain ⟨w,hw,e⟩ := s.diff hb a
    rw [← sub_add_sub_cancel _ (scale x (mask b) (scale x (vanish t) f)) _,
      ← map_sub,e,map_mul,pow_succ']
    have z : scale x (mask b) (coord x i) ∈ maximalIdeal (HolOs x) :=
      (HolRing.mem_maximalIdeal_iff _).mpr (by simp [s.centered i hb])
    exact Ideal.add_mem _ (Ideal.mul_mem_mul z (step _ hw)) (by rwa [← pow_succ'])

theorem Invariant.slice (nj : J ≠ ⊤) (f) (hf : f ∈ J) :
    scale x (mask b) f = 0 := by
  have ne := (maximalIdeal.isMaximal (HolOs x)).ne_top
  rw [← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isLocalRing _ ne,Ideal.mem_iInf]
  intro n
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have e : mask b * vanish b = 0 := funext fun i => by
      by_cases h : i ∈ b <;> simp [mask,vanish,h]
    have v := HolRing.value_mem nj hf
    have d := (s.truncate ih b (Finset.Subset.refl _) f hf).2
    rw [scale_mul,e,scale_zero,v] at d
    simpa [C] using d

end JSP1045.PinkBridge.Rotation
#print axioms JSP1045.PinkBridge.Rotation.Invariant.slice

end

/-! A single analytic function, nonzero on the punctured slice, suffices.
Some power of the product of cusp coordinates lies in the ideal generated
by its torsion translates. This does not require lower bounds on Fourier
coefficients or a general analytic Nullstellensatz. -/
noncomputable section
namespace JSP1045.PinkBridge.Rotation
open OAI.NumberTheory.Transcendence Analytic HolRing HolOs
open Filter Topology Set

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → ℂ}
  (b : Finset ι)

def twist (a : ι → ℚ) (j : ι) := if j ∈ b then turn (a j) else 1

@[simp] lemma twist_zero : twist b 0 = 1 := funext fun j => by simp [twist]

lemma twist_add (a c : ι → ℚ) : twist b (a+c) = twist b a * twist b c :=
  funext fun j => by by_cases h : j ∈ b <;> simp [twist,h,turn_add]

def core (P : Ideal (HolOs x)) : Ideal (HolOs x) :=
  ⨅ a, P.comap (scale x (twist b a)).toAlgHom.toRingHom

lemma mem_core {P : Ideal (HolOs x)} {h} :
    h ∈ core b P ↔ ∀ a, scale x (twist b a) h ∈ P := Ideal.mem_iInf

variable {b}

lemma core_invariant (e : ∀ i ∈ b, x i = 0) {P : Ideal (HolOs x)}
    (pr : P.IsPrime) (d : ∏ i ∈ b, coord x i ∉ P) :
    Invariant b (core b P) := by
  refine ⟨e,?_,?_⟩
  · intro i hi a h hh
    rw [mem_core] at hh ⊢
    intro c
    rw [scale_mul]
    have u : factor i (turn a) = twist b (fun j => if j = i then a else 0) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [factor,twist,hi]
      simp [factor,twist,hj]
    rw [u,← twist_add]
    exact hh _
  · intro i hi h hh
    rw [mem_core] at hh ⊢
    intro a
    have p := hh a
    rw [map_mul,scale_coord,e i hi] at p
    simp only [C, map_zero,sub_zero,add_zero,twist,if_pos hi] at p
    refine (pr.mem_or_mem p).resolve_left fun q => ?_
    rcases pr.mem_or_mem q with r|r
    · exact pr.ne_top (Ideal.eq_top_of_isUnit_mem _ r
        ((isUnit_iff_ne_zero.mpr (turn_ne _)).map _))
    exact d (P.prod_mem hi r)

theorem radical (e : ∀ i ∈ b, x i = 0) (f : HolOs x)
    (n : scale x (mask b) f ≠ 0) :
    (∏ i ∈ b, coord x i) ∈
      (Ideal.span (range fun a => scale x (twist b a) f)).radical := by
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  rintro P ⟨le,pr⟩
  by_contra h
  have ne : core b P ≠ ⊤ := by
    intro eq
    have u := (mem_core b).mp (show 1 ∈ core b P by rw [eq]; trivial) 0
    rw [map_one] at u
    exact pr.ne_top (Ideal.eq_top_of_isUnit_mem _ u isUnit_one)
  exact n ((core_invariant e pr h).slice ne f
    ((mem_core b).mpr fun a => le (Ideal.subset_span ⟨a,rfl⟩)))

theorem relation {f : (ι → ℂ) → ℂ} (e : ∀ i ∈ b, x i = 0) (h : HolAt f x)
    (n : ∃ᶠ y in 𝓝 x, f (dil x (mask b) y) ≠ 0) :
    ∃ (m : ℕ) (u : Finset (ι → ℚ)) (c : (ι → ℚ) → (ι → ℂ) → ℂ),
      (∀ a, HolAt (c a) x) ∧
      ∀ᶠ y in 𝓝 x, (∏ i ∈ b, y i)^m = ∑ a ∈ u, c a y * f (dil x (twist b a) y) := by
  have ne : scale x (mask b) (holGerm x f) ≠ 0 := by
    rw [scale_germ _ _ h]
    have t : HolAt (f ∘ dil x (mask b)) x :=
      (show HolAt f (dil x (mask b) x) by simpa using h).comp (dil_hol _ _)
    intro eq
    have u : holGerm x (f ∘ dil x (mask b)) = holGerm x (fun _ => 0) :=
      eq.trans (by rw [holGerm_const,map_zero])
    exact n ((holGerm_eq_iff t regAt_const).mp u |>.mono fun _ hz => not_not.mpr hz)
  obtain ⟨m,hm⟩ := radical e _ ne
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  refine ⟨m,c.support,fun a => (c a).rep,fun a => (c a).holAt_rep,?_⟩
  have hr (a) : HolAt (f ∘ dil x (twist b a)) x :=
    (show HolAt f (dil x (twist b a) x) by simpa using h).comp (dil_hol _ _)
  have l : HolAt (fun y : ι → ℂ => ∏ i ∈ b, y i) x := RegAt.prod fun i _ => regAt_apply i
  have r (a) := (c a).holAt_rep.mul (hr a)
  apply (holGerm_eq_iff (l.pow m) (RegAt.sum fun a _ => r a)).mp
  have hl (t : Finset ι) : holGerm x (fun y => ∏ i ∈ t, y i) = ∏ i ∈ t, coord x i := by
    induction t using Finset.induction_on with
    | empty => simp [holGerm_const]
    | @insert i t hi ih =>
      simp only [Finset.prod_insert hi]
      rw [holGerm_mul (regAt_apply i) (RegAt.prod fun j _ => regAt_apply j),ih]
      rfl
  have hp {g : (ι → ℂ) → ℂ} (u : HolAt g x) (k : ℕ) :
      holGerm x (fun y => g y ^ k) = (holGerm x g)^k := by
    induction k with
    | zero => simp [holGerm_const]
    | succ k ih => simp only [pow_succ, holGerm_mul (u.pow k) u,ih]
  have hs (t : Finset (ι → ℚ)) :
      holGerm x (fun y => ∑ a ∈ t, (c a).rep y * (f ∘ dil x (twist b a)) y) =
        ∑ a ∈ t, c a * scale x (twist b a) (holGerm x f) := by
    induction t using Finset.induction_on with
    | empty => simp [holGerm_const]
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      rw [holGerm_add (r a) (RegAt.sum fun i _ => r i),ih,
        holGerm_mul (c a).holAt_rep (hr a),holGerm_rep,scale_germ _ _ h]
  rw [hp l,hl,hs]
  exact hc.symm

end JSP1045.PinkBridge.Rotation
#print axioms JSP1045.PinkBridge.Rotation.relation
