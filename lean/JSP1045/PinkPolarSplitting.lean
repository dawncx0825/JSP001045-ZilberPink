import OAI.AlgebraicGeometry.ZilberPink.Pink.PrimeSeed
import OAI.NumberTheory.Transcendence.Groups.Arith.Bounded

/-! Integral reduction on an adjoint group is detected by a finite
family of its rational simple factors. The induction splits off one
factor at a time and only uses virtual integrality of rational sections. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups QGrp Set Module
open scoped Pointwise
attribute [local instance 100] LieRing.ofAssociativeRing

def IntegralRange {X : Type} {G : QGrp} (v : X → G) : Prop :=
  ∃ C : Set G, IsCompact C ∧ ∀ x, ∃ u ∈ G.pts ℤ, u * v x ∈ C

structure SimpleTest (G : QGrp) where
  H : QGrp
  f : G.Hom H
  onto : Function.Surjective f
  minimal : H.Minimal
  nontriv : Nontrivial H

namespace SimpleTest
variable {G H : QGrp} {X : Type}

def pre (s : SimpleTest H) (r : G.Hom H) (e : Function.Surjective r) : SimpleTest G :=
  ⟨s.H,s.f.comp r,s.onto.comp e,s.minimal,s.nontriv⟩

lemma into {v : X → H} (h : IntegralRange v) (i : H.Hom G) :
    ∃ C : Set G, IsCompact C ∧ ∀ x, ∃ u : H, i u ∈ G.pts ℤ ∧ i (u * v x) ∈ C := by
  have a : VLe (H.pts ℤ) ((G.pts ℤ).comap i.hom) :=
    (VLe.map_iff _).mp (vle_map_integral H.rational i.regular i.rationalOn_rep)
  obtain ⟨K,k,c⟩ := h
  have := a.finite
  let I := H.pts ℤ ⧸ ((G.pts ℤ).comap i.hom).subgroupOf (H.pts ℤ)
  let L := ⋃ t : I, (fun w => t.out.val⁻¹ * w) '' K
  have l : IsCompact L := isCompact_iUnion fun _ => k.image (continuous_const.mul continuous_id)
  refine ⟨_,l.image i.continuous,fun x => ?_⟩
  obtain ⟨u,hu,e⟩ := c x
  let t : I := (⟨u,hu⟩ : H.pts ℤ)
  have b : i (t.out.val⁻¹ * u) ∈ G.pts ℤ :=
    show t.out⁻¹ * (⟨u,hu⟩ : H.pts ℤ) ∈ ((G.pts ℤ).comap i.hom).subgroupOf (H.pts ℤ) from
      QuotientGroup.eq.mp t.out_eq
  exact ⟨_,b,_,mem_iUnion.mpr ⟨t,_,e,(mul_assoc ..).symm⟩,rfl⟩

variable {f : G.Hom H} {i : H.Hom G}

private lemma product {r : G.Hom f.kernel.group} (s : f.Factor i)
    (a : r.Factor f.kernel.inc) (c : f.kernel.group.Centerless) (g : G) :
    g = i (f g) * f.kernel.inc (r g) := by
  have z : r (i (f g)) = 1 := by
    rw [← Subgroup.mem_bot,← c,Subgroup.mem_center_iff]
    intro y
    have hy := s.comm (f g) _ ((f.mem_kernel _).mp (f.kernel.inc_mem y))
    have b := congrArg r hy.eq
    rw [map_mul,map_mul,a.section_eq] at b
    exact b.symm
  have e : (i (f g))⁻¹ * g ∈ f.kernel.inside := (f.mem_kernel _).mpr (by
    rw [map_mul,map_inv,s.section_eq,inv_mul_cancel])
  let y : f.kernel.group := ⟨_,e⟩
  have u : r g = y := by
    have eq : f.kernel.inc y = (i (f g))⁻¹ * g := rfl
    rw [← a.section_eq y,eq,map_mul,map_inv,z,inv_one,one_mul]
  rw [u,show f.kernel.inc y = (i (f g))⁻¹ * g from rfl,mul_inv_cancel_left]

private lemma combine {r : G.Hom f.kernel.group} (s : f.Factor i)
    (a : r.Factor f.kernel.inc) (c : f.kernel.group.Centerless) (v : X → G)
    (u : IntegralRange (f ∘ v)) (w : IntegralRange (r ∘ v)) :
    IntegralRange v := by
  obtain ⟨K,k,h⟩ := into u i
  obtain ⟨L,l,b⟩ := into w f.kernel.inc
  refine ⟨_,k.mul l,fun x => ?_⟩
  obtain ⟨y,hy,ey⟩ := h x
  obtain ⟨z,hz,ez⟩ := b x
  refine ⟨_,mul_mem hy hz,_,ey,_,ez,?_⟩
  have t := s.comm (f (v x)) _ ((f.mem_kernel _).mp (f.kernel.inc_mem z))
  simp only [Function.comp_apply,map_mul]
  conv_rhs => rw [product s a c (v x)]
  simp only [mul_assoc]
  rw [← mul_assoc (i (f _)),t.eq,mul_assoc]

private lemma dimension {x : G.lie} (d : f.d x ≠ 0) :
    finrank ℂ f.kernel.group.lie < finrank ℂ G.lie := by
  let j := f.kernel.inc.d.toLinearMap
  have inj : Function.Injective j := f.kernel.inc.inj_d f.kernel.injective
  have le := LinearMap.finrank_le_finrank_of_injective inj
  refine lt_of_le_of_ne le ?_
  intro e
  have a : Function.Surjective j := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp inj
  have hx : x ∈ f.kernel.skin := by rw [f.kernel.skin_eq_range]; exact a _
  rw [f.skin_kernel] at hx
  exact d hx


private lemma tests_aux (n : ℕ) (hn : finrank ℂ G.lie ≤ n) (c : G.AdjointReductive) :
    ∃ (I : Type) (_ : Fintype I) (s : I → SimpleTest G),
       (∀ X : G.lie, (∀ i, (s i).f.d X = 0) → X = 0) ∧
       ∀ (Y : Type) (v : Y → G), (∀ i, IntegralRange ((s i).f ∘ v)) → IntegralRange v := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases z : ∀ x : G.lie, x = 0
    · have fin : Finite G := G.api.lieOf_bot_iff.mp (by
        apply bot_unique
        intro X hX
        exact congrArg Subtype.val (z ⟨X,hX⟩))
      refine ⟨Empty,inferInstance,Empty.elim,fun x _ => z x,fun Y v _ =>
        ⟨univ,(Set.toFinite _).isCompact,fun _ => ⟨1,one_mem _,trivial⟩⟩⟩
    obtain ⟨x,hx⟩ := not_forall.mp z
    obtain ⟨J,p,hp,d,m⟩ := c.exists_minimal_factor x hx
    obtain ⟨j,hj⟩ := c.factor p hp
    obtain ⟨r,hr⟩ := c.retract p.normal_kernel
    have s := c.normal p.normal_kernel
    obtain ⟨I,fi,t,ker,red⟩ := ih _ ((dimension d).trans_le hn) le_rfl s
    let w : SimpleTest G := ⟨J,p,hp,m,nontrivial_of_lie d⟩
    let u (i : Option I) : SimpleTest G := i.elim w (fun k => (t k).pre r hr.surj)
    refine ⟨Option I,inferInstance,u,fun y e => ?_,fun Y v ev =>
      combine hj hr s.centerless v (ev none) (red Y (r ∘ v) (fun i => ev (some i)))⟩
    have py : y ∈ p.kernel.skin := by rw [p.skin_kernel]; exact e none
    have ry : r.d y = 0 := ker _ (fun i => by
      rw [← Hom.d_comp]
      exact e (some i))
    obtain ⟨v,rfl⟩ := (p.kernel.mem_skin _).mp py
    have eq : r.comp p.kernel.inc = p.kernel.group.id := Hom.ext_fun hr.section_eq
    rw [← Hom.d_comp,eq,d_id] at ry
    rw [ry,map_zero]

theorem tests (c : G.AdjointReductive) :
    ∃ (I : Type) (_ : Fintype I) (s : I → SimpleTest G),
       (∀ X : G.lie, (∀ i, (s i).f.d X = 0) → X = 0) ∧
       ∀ (Y : Type) (v : Y → G), (∀ i, IntegralRange ((s i).f ∘ v)) → IntegralRange v :=
  tests_aux _ le_rfl c

end SimpleTest
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.SimpleTest.tests
