import JSP1045.PrymVanQuotient
import JSP1045.PrymVanSplit
import JSP1045.PrymVanRich

/-! The deck-invariant part of H¹ of a fiber is the ambient part, and
the quotient supports a sharp Picard–Lefschetz variation. -/
noncomputable section
namespace JSP1045.Prym.DoubleCover
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle MumfordTate.M Analytic
open Set Filter Topology Vanishing AffineSpace Betti Pencil

variable {X S : Scheme.{0}} {L : X.Line} {ι : Type} [Fintype ι]
    (w : ι → X.Raw) (π : X ⟶ S) (s : S.pt ℂ)
    (D : DoubleCover ((𝔸(ι;X) ↘ X).lineMap L) (delta w))
    {B : Type} [TopologicalSpace B] (e : (ι → ℂ) ≃ₜ B × ℂ)
    (F : VanPacket (Space π s D) (B × ℂ))
    (he : ∀ z, F.f z = e (params π s D z))

abbrev coverMap (a : F.good) : C(F.Y a,π.An s) := (curve π s D).comp (subVal _)

variable [T2Space (π.An s)]

lemma pair (a : F.good) :
    OrbitPair (coverMap w π s D F a) ((deck w π s D e F he).fiber a) := by
  have : T2Space (B × ℂ) := F.sep_base
  have : CompactSpace (F.Y a) := isCompact_iff_compactSpace.mp
    (F.proper.isCompact_preimage isCompact_singleton)
  refine ⟨?_,(coverMap w π s D F a).continuous.isProperMap.isClosedMap,?_,
    fun y => Subtype.ext (involution_sq π s D y.val),?_⟩
  · intro x
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq
      ((pt x.val (e.symm a.val)).eval (delta w)) (by decide : 0 < 2)
    obtain ⟨z,qz,hz,-⟩ := realize π s D x (e.symm a.val) r hr
    have m : z ∈ F.Y a := by
      change F.f z = a.val
      rw [he,hz,e.apply_symm_apply]
    exact ⟨⟨z,m⟩,qz⟩
  · intro z
    exact congrArg ((𝔸(ι;X) ↘ X).an (π' := π) rfl) (involution_base π s D z.val)
  · intro x y h
    have eq : params π s D x.val = params π s D y.val := by
      apply e.injective
      rw [← he,← he]
      exact (show F.f x.val = a.val from x.prop).trans
        (show F.f y.val = a.val from y.prop).symm
    have be : base π s D x.val = base π s D y.val :=
      (parameters π s (ι := ι)).injective (Prod.ext h eq)
    rcases D.universal.pt_alternative x.val.val y.val.val (congrArg Subtype.val be) with h|h
    · exact Or.inl (Subtype.ext (Subtype.ext h))
    · exact Or.inr (Subtype.ext (Subtype.ext h))

theorem ambient (slc : ∀ a : F.good, StronglyLocallyContractibleSpace (F.Y a)) :
    (deck w π s D e F he).Ambient := by
  intro a y
  have := F.sep
  have := slc a
  let d := deck w π s D e F he
  rw [toKernel_zero]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := ((pair w π s D e F he a).invariant y).mp h
    exact ⟨pullH ℚ (curve π s D) 1 z,(pullH_comp_apply ..).symm.trans hz⟩
  · rintro ⟨z,rfl⟩
    change pullH ℚ (d.fiber a) 1 _ = _
    have i : (subVal (F.Y a)).comp (d.fiber a) = (involution π s D).comp (subVal _) := rfl
    rw [← pullH_comp_apply,i,pullH_comp_apply,involution_trivial,LinearMap.id_apply]

variable [CManifold (π.An s)]
    (b : B) (u v : ι → ℂ) (hw : ∀ i, (L^2).Reg (w i))
    (lin : ∀ t : ℂ, e.symm (b,t) = u + t • v)
include he hw lin

theorem pencil {N : Set (F.PB b)} (p : IsPencil 2 F.f F.good b N)
    (conn : PathConnectedSpace F.good)
    (dim : ∀ x : π.An s, 0 < cdim x)
    (fin : {x | coef w π s v x = 0}.Finite)
    (coprime : ∀ x, coef w π s v x = 0 → coef w π s u x ≠ 0) :
    PencilH1 F b N :=
  ⟨p,pencil_total w π s D e F b u v hw he lin dim fin coprime,conn⟩

theorem sharp {N : Set (F.PB b)} (p : IsPencil 2 F.f F.good b N)
    (conn : PathConnectedSpace F.good)
    (dim : ∀ x : π.An s, 0 < cdim x)
    (fin : {x | coef w π s v x = 0}.Finite)
    (coprime : ∀ x, coef w π s v x = 0 → coef w π s u x ≠ 0)
    (slc : ∀ a : F.good, StronglyLocallyContractibleSpace (F.Y a))
    (ok : F.good ∈ 𝓝 (e v)) (a : F.good) [Nontrivial (kernel F a)] :
    SharpVariation (action (F := F) (a := a) (b := a)) := by
  have P := pencil w π s D e F he b u v hw lin p conn dim fin coprime
  exact P.sharp ((rotation w π s D e F b u v he lin ok).live P (ambient w π s D e F he slc) a) a

end JSP1045.Prym.DoubleCover
#print axioms JSP1045.Prym.DoubleCover.sharp
