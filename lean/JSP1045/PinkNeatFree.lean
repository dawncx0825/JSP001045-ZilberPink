import OAI.AlgebraicGeometry.ZilberPink.Pink.TransporterBounds
import OAI.AlgebraicGeometry.ZilberPink.Pink.CommutatorIndex
import OAI.AlgebraicGeometry.ZilberPink.Pink.CharacterBounds
import OAI.AlgebraicGeometry.ZilberPink.Pink.IntegralNeat
import OAI.NumberTheory.Transcendence.Groups.Arith.Neat
import OAI.NumberTheory.Transcendence.Groups.Arith.Levels

/-! Neat arithmetic stabilizers modulo the centre.
The compact transporter argument is adapted from OpenAI math,
OAI/AlgebraicGeometry/ZilberPink/Pink/ArithTransport.lean (Apache-2.0).
It uses only one direction of arithmetic commensurability. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups
attribute [local instance 100] LieRing.ofAssociativeRing

theorem neat_conj {D : Datum} (K : D.Level) (nk : DefinedOver.LevelNeat K.val)
    (a : D.P.af) : DefinedOver.LevelNeat (K.val.comap (MulAut.conj a⁻¹).toMonoidHom) := by
  intro t
  apply (nk (t * a)).mono
  intro g hg
  obtain ⟨h,he⟩ := DefinedOver.mem_levelAt.mp hg
  refine DefinedOver.mem_levelAt.mpr ⟨h,?_⟩
  simpa only [Subgroup.mem_comap,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,
    inv_inv,mul_inv_rev,mul_assoc] using he

private theorem covered {G X : Type} {Y : Type*} [Group G] {H L : Subgroup G}
    (v : VLe H L) {a : X → G} (h : ∀ x, a x ∈ H) {p : X → Y}
    (e : ∀ g ∈ H, (range fun x : {x | g⁻¹ * a x ∈ L} => p x.val).Finite) :
    (range p).Finite := by
  have := v.finite
  apply (finite_iUnion fun q : H ⧸ L.subgroupOf H => e q.out.val q.out.property).subset
  rintro _ ⟨x,rfl⟩
  let q : H ⧸ L.subgroupOf H := (⟨_,h x⟩ : H)
  have : q.out.val⁻¹ * a x ∈ L :=
    show q.out⁻¹ * ⟨_,h x⟩ ∈ L.subgroupOf H from QuotientGroup.eq.mp q.out_eq
  exact mem_iUnion.mpr ⟨q,⟨x,this⟩,rfl⟩

theorem arith_transport_center (m : PointedDomain) (K : m.Level)
    {C D : Set m.dom} (c : IsCompact C) (d : IsCompact D) :
    (range fun g : {g : m.P // g ∈ m.Gamma K ∧ ∃ x ∈ C, m.act g x ∈ D} =>
      (g.val : m.P ⧸ Subgroup.center m.P)).Finite := by
  obtain ⟨P⟩ := m.P.exists_full
  have vl : VLe (m.Gamma K) (m.P.pts ℤ) := by
    rw [m.Gamma_levelAt K]
    exact (DefinedOver.IsLevel.arithmetic K.property 1).commensurable.vle.trans_le' inf_le_right
  let T := {g : m.P // g ∈ m.Gamma K ∧ ∃ x ∈ C, m.act g x ∈ D}
  refine covered (vl.trans (m.P.vle_charter.inf P.rep.vle_integral))
    (a := fun t : T => t.val) (fun t => t.property.1) ?_
  intro a ha
  have am := inv_mem (m.Gamma_moves K ha)
  obtain ⟨_,k,r⟩ := m.transporter P c (d.image (m.cont_act a⁻¹))
  refine finite_range_factors (fun t => P.rep (a⁻¹ * t.val.val)) ?_ _ ?_
  · refine QGrp.finite_compact _ (fun t => t.property.2) k ?_
    intro t
    obtain ⟨u,hu,hd⟩ := t.val.property.2
    have gm := m.Gamma_moves K t.val.property.1
    refine r _ (mul_mem am gm) t.property.1 _ hu ?_
    rw [PointedDomain.act_mul am gm]
    exact ⟨_,hd,rfl⟩
  · intro t u e
    dsimp only at e
    apply QuotientGroup.eq.mpr
    apply (P.full_center m.D.conn _).mp
    rw [show t.val.val⁻¹ * u.val.val = (a⁻¹ * t.val.val)⁻¹ * (a⁻¹ * u.val.val) by
      rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left],map_mul,map_inv,e,inv_mul_cancel]

theorem neat_fixed (m : PointedDomain) (K : m.Level) (nk : DefinedOver.LevelNeat K.val)
    {g : m.P} (hg : g ∈ m.Gamma K) {x : m.dom} (h : m.act g x = x) :
    g ∈ Subgroup.center m.P := by
  have gm := m.Gamma_moves K hg
  have fix (n : ℕ) : m.act (g ^ n) x = x := by
    induction n with
    | zero => rw [pow_zero,PointedDomain.act_one]
    | succ n ih => rw [pow_succ,PointedDomain.act_mul (pow_mem gm n) gm,h,ih]
  have fin := arith_transport_center m K (isCompact_singleton (x := x))
    (isCompact_singleton (x := x))
  obtain ⟨r,s,hrs,he⟩ := fin.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => ((g ^ n : m.P) : m.P ⧸ Subgroup.center m.P))
    (fun n => by exact ⟨⟨g^n,pow_mem hg n,x,rfl,fix n⟩,rfl⟩)
  have hs : g ^ (s-r) ∈ Subgroup.center m.P := by
    have eq := QuotientGroup.eq.mp he
    rw [show g ^ s = g ^ r * g ^ (s-r) from by rw [← pow_add,Nat.add_sub_of_le hrs.le],
      inv_mul_cancel_left] at eq
    exact eq
  have hn : Neat (m.Gamma K) :=
    (nk 1).mono (by rw [m.Gamma_levelAt]; exact inf_le_right)
  rw [← subgroupCenter_subgroupOf] at hs ⊢
  exact (hn g hg).mem_of_pow_mem m.P.closed.subgroupCenter (Nat.sub_pos_of_lt hrs) hs

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.neat_conj
#print axioms JSP1045.PinkBridge.arith_transport_center
#print axioms JSP1045.PinkBridge.neat_fixed
