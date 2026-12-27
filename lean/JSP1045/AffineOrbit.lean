module
import all OAI.NumberTheory.Transcendence.Geo.An.SolDense
public import JSP1045.AffineLift

/-! Orbit products on finite Galois covers. Restriction is open,
and off a proper algebraic subset admits local continuous sections. -/
@[expose] public noncomputable section
namespace JSP1045.AffineUnit
open _root_.Topology Filter Set Function
open OAI.NumberTheory.Transcendence

variable {k R B : Type} [Field k] [CommRing R] [CommRing B]
    [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
    {σ : k →+* ℂ}

def res (R : Type) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    (x : Sol σ B) : Sol σ R := x.comp (IsScalarTower.toAlgHom ..)

local notation "G" => B ≃ₐ[R] B

def twist (g : G) (x : Sol σ B) : Sol σ B := x.comp (g.toAlgHom.restrictScalars k)

lemma twist_continuous (g : G) : Continuous (twist g (σ := σ)) := Sol.continuous_comp _

lemma res_twist (g : G) (x : Sol σ B) : res R (twist g x) = res R x :=
  Sol.ext fun r => congrArg x (g.commutes r)

variable [Finite (B ≃ₐ[R] B)] [Algebra.IsInvariant R B (B ≃ₐ[R] B)]

lemma orbit {x y : Sol σ B} (e : res R x = res R y) : ∃ g : G, twist g x = y :=
  Sol.Orbit.orbit (R := R) e

lemma open_res (hq : IsQuotientMap (res R (σ := σ) (B := B))) :
    IsOpenMap (res R (σ := σ) (B := B)) := Sol.Orbit.open_res hq

private lemma inverse_on {T U : Type} [TopologicalSpace T] [TopologicalSpace U] {p : T → U}
    (sur : Surjective p) (ho : IsOpenMap p) {V : Set T} (hv : IsOpen V) (hi : InjOn p V)
    {x : T} (hx : x ∈ V) :
    ∃ l : U → T, RightInverse l p ∧ ∀ᶠ y in 𝓝 (p x), ContinuousAt l y := by
  classical
  have hl (y : U) : ∃ t, p t = y ∧ (y ∈ p '' V → t ∈ V) := by
    by_cases h : y ∈ p '' V
    · obtain ⟨t,ht,rfl⟩ := h
      exact ⟨t,rfl,fun _ => ht⟩
    obtain ⟨t,rfl⟩ := sur y
    exact ⟨t,rfl,fun w => False.elim (h w)⟩
  choose l h using hl
  have he : LeftInvOn l p V := fun t ht =>
    hi ((h _).2 (mem_image_of_mem _ ht)) ht (h _).1
  have cl := (ho.domRestrict hv).continuousOn_image_of_leftInvOn he
  exact ⟨l,fun y => (h y).1,((ho _ hv).eventually_mem (mem_image_of_mem _ hx)).mono
    fun y hy => cl.continuousAt ((ho _ hv).mem_nhds hy)⟩

lemma local_lift (hq : IsQuotientMap (res R (σ := σ) (B := B))) {x : Sol σ B}
    (free : ∀ g : G, twist g x = x → g = 1) :
    ∃ l : Sol σ R → Sol σ B, RightInverse l (res R) ∧
      ∀ᶠ y in 𝓝 (res R x), ContinuousAt l y := by
  have h : ∀ᶠ z : Sol σ B × Sol σ B in 𝓝 (x,x),
      ∀ g : G, twist g z.1 = z.2 → g = 1 := by
    refine eventually_all.mpr fun g => ?_
    by_cases e : g = 1
    · exact .of_forall fun _ _ => e
    have ne : twist g x ≠ x := mt (free g) e
    have op : IsOpen {z : Sol σ B × Sol σ B | twist g z.1 ≠ z.2} :=
      (isClosed_eq ((twist_continuous g).comp continuous_fst) continuous_snd).isOpen_compl
    exact (op.eventually_mem (x := (x,x)) ne).mono fun _ hn t => (hn t).elim
  obtain ⟨V,W,hv,hx,hw,hy,hs⟩ := mem_nhds_prod_iff'.mp h
  apply inverse_on hq.surjective (open_res hq) (hv.inter hw) _ ⟨hx,hy⟩
  intro a ha b hb e
  obtain ⟨g,hg⟩ := orbit e
  have eg := hs (mk_mem_prod ha.1 hb.2) g hg
  subst g
  exact hg

variable [Algebra.IsIntegral R B] [IsDomain B] [IsDomain R]

omit [Algebra.IsInvariant R B (B ≃ₐ[R] B)] in
lemma discriminant :
    ∃ r : R, r ≠ 0 ∧ ∀ x : Sol σ B, res R x r ≠ 0 → ∀ g : G, twist g x = x → g = 1 := by
  classical
  let := Fintype.ofFinite (B ≃ₐ[R] B)
  have step (g : G) : ∃ r : R, r ≠ 0 ∧ ∀ x : Sol σ B,
      res R x r ≠ 0 → twist g x = x → g = 1 := by
    by_cases h : g = 1
    · exact ⟨1,one_ne_zero,fun _ _ _ => h⟩
    obtain ⟨b,hb⟩ : ∃ b, g b ≠ b := by
      by_contra! he
      exact h (AlgEquiv.ext he)
    obtain ⟨r,hr,hd⟩ := (Algebra.IsIntegral.isIntegral (R := R) (g b - b)).isAlgebraic.exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hb))
    refine ⟨r,hr,fun x hn e => False.elim (hn ?_)⟩
    have he : x (g b) = x b := DFunLike.congr_fun e b
    have w := map_dvd x hd
    rw [map_sub,he,sub_self,zero_dvd_iff] at w
    exact w
  choose r hr h using step
  refine ⟨∏ g, r g,Finset.prod_ne_zero_iff.mpr fun g _ => hr g, fun x hx g e => h g x ?_ e⟩
  rw [map_prod] at hx
  exact Finset.prod_ne_zero_iff.mp hx g (Finset.mem_univ _)

end JSP1045.AffineUnit
#print axioms JSP1045.AffineUnit.local_lift
#print axioms JSP1045.AffineUnit.discriminant
