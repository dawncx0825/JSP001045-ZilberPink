import JSP1045.PinkOrbit
import JSP1045.PinkSymmetricAlgebra
import OAI.AlgebraicGeometry.ZilberPink.AG.Proper

/-! Algebraic orbit images without a freeness condition. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence Analytic MixedTate.Jets.Global
open AlgebraicGeometry PSpace

variable {X Y : Type} [Var X] [Var Y]

theorem zlc_of_proper_range {f : X → Y} (hm : Morph f)
    (hp : IsProperMap (rangeFactorization f)) : ZLC (range f) := by
  let s := range f
  have hs : ZK s := hm.zk_range
  have hb : ZK (zcl s \ s) := zc_zcl.zk.sdiff hs
  have eq : s = (zcl (zcl s \ s))ᶜ ∩ zcl s := by
    apply Set.Subset.antisymm
    · rintro _ ⟨a,rfl⟩
      refine ⟨?_,subset_zcl (mem_range_self a)⟩
      rw [mem_compl_iff, ← hb.closure_eq, ← hs.closure_eq]
      exact avoids hp a
    · intro y hy
      exact Classical.byContradiction fun h => hy.1 (subset_zcl ⟨hy.2,h⟩)
  change ZLC s
  rw [eq]
  exact zc_zcl.compl.zlc.inter zc_zcl.zlc

structure OrbitAction (G X : Type) [Group G] [Var X] where
  t : G → X → X
  one : t 1 = id
  mul (k l : G) : t l ∘ t k = t (k*l)
  fin : (range t).Finite
  alg (k : G) : Morph (t k)

variable {G : Type} [Group G]

theorem algebraic_orbit (A : OrbitAction G X) (qp : IsQuasiProjective (model X).π) :
    ∃ (Y : Type) (_ : Var Y) (q : X → Y), IsQuasiProjective (model Y).π ∧
      ProperMorph q ∧ Function.Surjective q ∧ ∀ a b, q a = q b ↔ ∃ k, A.t k b = a := by
  classical
  obtain ⟨ι,hι,e,he⟩ := quasiProjective_iff.mp qp
  let : Fintype ι := Fintype.ofFinite ι
  let I := ↥(range A.t)
  let : Fintype I := A.fin.fintype
  let F (a : X) (i : I) := e (i.val a)
  let j : I := ⟨id,1,A.one⟩
  have alg (i : I) : Morph (fun a => F a i) := by
    obtain ⟨_,k,rfl⟩ := i
    exact he.morph.comp (A.alg k)
  have cont : Continuous F := continuous_pi fun i => (alg i).continuous
  have hp := Symmetric.proper F cont j he.isEmbedding.isInducing
    (fun a i => ⟨i.val a,rfl⟩)
  let f := Symmetric.symm ∘ F
  have mf : Morph f := morph_symm (fun i a => F a i) alg
  have pf : IsProperMap (rangeFactorization f) := by
    let r : range f → range (cp.symm ∘ f) := fun a =>
      ⟨cp.symm a.val,by obtain ⟨_,a,rfl⟩ := a; exact mem_range_self a⟩
    have cr : Continuous r :=
      (cp.symm.continuous.comp continuous_subtype_val).subtype_mk _
    exact isProperMap_of_comp_of_t2 (mf.continuous.subtype_mk _) cr hp
  let R (k : G) (i : I) : I := ⟨i.val ∘ A.t k,by
    obtain ⟨l,hl⟩ := i.property
    exact ⟨k*l,by rw [← hl,A.mul]⟩⟩
  have rev (k : G) (i : I) : R k⁻¹ (R k i) = i := by
    apply Subtype.ext
    change (i.val ∘ A.t k) ∘ A.t k⁻¹ = i.val
    rw [Function.comp_assoc,A.mul,inv_mul_cancel,A.one,Function.comp_id]
  let P (k : G) : Equiv.Perm I :=
    ⟨R k,R k⁻¹,rev k,fun i => by simpa only [inv_inv] using rev k⁻¹ i⟩
  have : Fact (ZLC (range f)) := ⟨zlc_of_proper_range mf pf⟩
  refine ⟨range f,inferInstance,rangeFactorization f,imm_val.quasiProjective inferInstance,
    (properMorph_iff qp).mpr ⟨morph_subtype_iff.mpr mf,pf⟩,rangeFactorization_surjective,?_⟩
  intro a b
  rw [Subtype.ext_iff]
  change Symmetric.symm (F a) = Symmetric.symm (F b) ↔ _
  constructor
  · intro hab
    obtain ⟨⟨_,k,rfl⟩,hk⟩ := Symmetric.separates hab j
    exact ⟨k,he.injective hk⟩
  · rintro ⟨k,rfl⟩
    exact Symmetric.perm (F b) (P k)

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.algebraic_orbit
