import JSP1045.PinkGrowthBasis

/-! Clearing the structure constants once, before moving the lattice. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Matrix OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Module
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped nonZeroDivisors

variable {G : QGrp} {ι : Type} [Fintype ι]

structure LieFrame (G : QGrp) (ι : Type) [Fintype ι] where
  b : Basis ι ℂ G.lie
  r : RatBasis b
  e : Basis ι ℝ (RealLie G)
  coord : ∀ v i, (e.equivFun v i : ℂ) = b.equivFun v.val i
  agree : ∀ i, (e i).val = b i
  bracket : ∀ i j k, ∃ z : ℤ, e.equivFun ⁅e i,e j⁆ k = z

theorem make_frame (G : QGrp) : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieFrame G ι) := by
  obtain ⟨ι,_,b,hb⟩ := rational_coordinates G
  have r : RatBasis b := fun σ i => Subtype.ext (hb i σ (.rat _))
  let c (t : ι × ι × ι) (_ : Unit) := b.equivFun ⁅b t.1,b t.2.1⁆ t.2.2
  have hd (t) : ∃ d : ℤ⁰, ∀ x : Unit, (d.val : ℂ) * c t x ∈ (⊥ : Subring ℂ) := by
    obtain ⟨q,hq⟩ := isRationalPoint_iff.mp (r.bracket t.1 t.2.1 t.2.2)
    refine ⟨⟨q.den,mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast q.den_nz)⟩,
      fun x => Subring.mem_bot.mpr ⟨q.num,?_⟩⟩
    change (q.num:ℂ) = ((q.den:ℤ):ℂ) * b.equivFun ⁅b t.1,b t.2.1⁆ t.2.2
    rw [← hq,← map_intCast (algebraMap ℚ ℂ),← map_intCast (algebraMap ℚ ℂ),← map_mul]
    rw [Int.cast_natCast]
    rw [mul_comm,Rat.mul_den_eq_num]
  obtain ⟨d,h⟩ := exists_common_denom ⊥ c hd
  let u : ℂˣ := Units.mk0 (d.val : ℂ) (by exact_mod_cast nonZeroDivisors.ne_zero d.property)
  let a := u • b
  have ra : RatBasis a := by
    intro σ i
    change G.lieGal σ ((d.val : ℂ) • b i) = (d.val : ℂ) • b i
    rw [map_smulₛₗ,map_intCast,r σ]
  obtain ⟨e,co,ag⟩ := ra.real
  refine ⟨ι,_,⟨⟨a,ra,e,co,ag,fun i j k => ?_⟩⟩⟩
  obtain ⟨z,hz⟩ := Subring.mem_bot.mp (h (i,j,k) ())
  refine ⟨z,Complex.ofReal_injective ?_⟩
  rw [co,Complex.ofReal_intCast]
  change a.equivFun ⁅(e i).val,(e j).val⁆ k = _
  rw [ag,ag]
  change b.equivFun (u⁻¹ • ⁅(u.val) • b i,(u.val) • b j⁆) k = _
  rw [smul_lie,← Units.smul_def,inv_smul_smul,lie_smul,map_smul,Pi.smul_apply,smul_eq_mul]
  exact hz.symm

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.make_frame
