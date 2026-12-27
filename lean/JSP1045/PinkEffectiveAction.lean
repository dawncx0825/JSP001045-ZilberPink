import OAI.AlgebraicGeometry.ZilberPink.Pink.TransporterBounds
import OAI.AlgebraicGeometry.ZilberPink.Pink.Projection

/-! Finiteness for the action on the domain, including a nontrivial center. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups
variable {m : PointedDomain}

theorem central_fix {z : m.P} (hz : z ∈ m.moves) (hc : z ∈ Subgroup.center m.P)
    {x : m.dom} (hx : m.act z x = x) : m.act z = id := by
  let b : m.D.plus := ⟨z,m.moves_le hz⟩
  have e : b • x.val = x.val := (act_val hz x).symm.trans (congrArg Subtype.val hx)
  funext y
  apply Subtype.ext
  rw [act_val hz]
  change b • y.val = y.val
  obtain ⟨g,hg⟩ := m.D.transitive x.val y.val
  have comm : g*b = b*g := Subtype.ext (Subgroup.mem_center_iff.mp hc g.val)
  rw [← hg,← mul_smul,← comm,mul_smul,e]

theorem finite_transport (m : PointedDomain) (K : m.Level) {C : Set m.dom}
    (fp : (Set.range fun g : {g : m.P // g ∈ m.Gamma K ∧ ∃ x ∈ C, m.act g x ∈ C} =>
      QuotientGroup.mk (s := Subgroup.center m.P) g.val).Finite) :
    {t : m.dom → m.dom | ∃ g ∈ m.Gamma K, t = m.act g ∧ ∃ x ∈ C, t x ∈ C}.Finite := by
  let I := {g : m.P // g ∈ m.Gamma K ∧ ∃ x ∈ C, m.act g x ∈ C}
  let p (i : I) := (QuotientGroup.mk i.val : m.P ⧸ Subgroup.center m.P)
  let B (a : m.P ⧸ Subgroup.center m.P) := {t | ∃ i : I, p i = a ∧ t = m.act i.val}
  have h (i : I) : i.val ∈ m.moves := m.Gamma_moves K i.property.1
  have b (a) (ha : a ∈ range p) : (B a).Finite := by
    obtain ⟨j,rfl⟩ := ha
    let r (t : m.dom → m.dom) := (t m.pt).val
    refine Set.Finite.of_injOn (f := r) ?_ ?_ (m.D.finite (m.D.h (r (m.act j.val))))
    · rintro _ ⟨i,e,rfl⟩
      have hz : j.val⁻¹*i.val ∈ Subgroup.center m.P := QuotientGroup.eq.mp e.symm
      let z := j.val⁻¹*i.val
      have hm : z ∈ m.moves := m.moves.mul_mem (inv_mem (h j)) (h i)
      have ee : m.act i.val m.pt = m.act j.val (m.act z m.pt) := by
        rw [← act_mul (h j) hm,show j.val*z = i.val from mul_inv_cancel_left _ _]
      change m.D.h (m.act i.val m.pt).val = m.D.h (m.act j.val m.pt).val
      rw [ee,act_val (h j),act_val (h j),act_val hm]
      apply Hodge.ext_fun
      intro t
      rw [m.D.equivariant,m.D.equivariant,m.D.equivariant]
      have comm : m.D.h m.pt.val t * z = z * m.D.h m.pt.val t := Subgroup.mem_center_iff.mp hz _
      simp only [← comm,mul_inv_cancel_right]
    · rintro _ ⟨i,ei,rfl⟩ _ ⟨k,ek,rfl⟩ e
      have hz : i.val⁻¹*k.val ∈ Subgroup.center m.P := QuotientGroup.eq.mp (ei.trans ek.symm)
      have hm := m.moves.mul_mem (inv_mem (h i)) (h k)
      have he : m.act (i.val⁻¹*k.val) m.pt = m.pt := by
        rw [act_mul (inv_mem (h i)) (h k),← show m.act i.val m.pt = m.act k.val m.pt from Subtype.ext e,
          ← act_mul (inv_mem (h i)) (h i),inv_mul_cancel,act_one]
      funext u
      have t := act_mul (h i) hm u
      rw [mul_inv_cancel_left,central_fix hm hz he,id_eq] at t
      exact t.symm
  apply (fp.biUnion b).subset
  rintro _ ⟨g,hg,rfl,e⟩
  let i : I := ⟨g,hg,e⟩
  exact mem_biUnion (mem_range_self i) ⟨i,rfl,rfl⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.finite_transport
