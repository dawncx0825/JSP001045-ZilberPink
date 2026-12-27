/-
SPDX-License-Identifier: Apache-2.0
The open projection argument adapts Pink/Countable.lean from OpenAI/math
commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-/
import JSP1045.PinkEffectiveAction
import JSP1045.PinkNeatFree
import JSP1045.PinkMapTest

noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink AG Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups

theorem no_collision (m : PointedDomain) (K : m.Level) (nk : DefinedOver.LevelNeat K.val)
    (x : m.dom) : ∃ U : Set m.dom, IsOpen U ∧ x ∈ U ∧ ∀ u ∈ U, ∀ v ∈ U,
      ∀ g ∈ m.Gamma K, m.act g u = v → u = v := by
  have := m.t2
  have := m.locCompact
  obtain ⟨C,c,hc⟩ := exists_compact_mem_nhds x
  let S := {t : m.dom → m.dom | ∃ g ∈ m.Gamma K, t = m.act g ∧ ∃ x ∈ C, t x ∈ C}
  have fs : S.Finite := finite_transport m K (arith_transport_center m K c c)
  have ev : ∀ᶠ z in 𝓝 (x,x), ∀ t ∈ S, t z.1 = z.2 → z.1 = z.2 := by
    apply (eventually_all_finite fs).mpr
    rintro _ ⟨g,hg,rfl,_⟩
    by_cases he : m.act g x = x
    · rw [central_fix (m.Gamma_moves K hg) (neat_fixed m K nk hg he) he]
      exact .of_forall fun _ h => h
    have n : ∀ᶠ z in 𝓝 (x,x), m.act g z.1 ≠ z.2 :=
      (((m.cont_act g).comp continuous_fst).continuousAt.ne_iff_eventually_ne
        continuous_snd.continuousAt).mp he
    exact n.mono fun _ h e => (h e).elim
  obtain ⟨U,ho,hu,sub⟩ := exists_nhds_square (inter_mem (prod_mem_nhds hc hc) ev)
  refine ⟨U,ho,hu,?_⟩
  intro u h v k g hg e
  obtain ⟨⟨a,b⟩,p⟩ := sub (show (u,v) ∈ U ×ˢ U from ⟨h,k⟩)
  exact p _ ⟨g,hg,rfl,u,a,e.symm ▸ b⟩ e

variable {D : Datum} {K : D.Level}
theorem open_double (K : D.Level) (a : D.P.af) : IsOpenMap (proj D K a) := by
  intro u hu
  apply (quotient D K).isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨b,x⟩ ⟨y,hy,he⟩
  obtain ⟨g,rfl,hg⟩ := (proj_eq K x y b a).mp he.symm
  have h1 := (Datum.continuous_smul (D.rationalLift g)).comp
    (continuous_snd (X := D.P.af))
  have h2 := (continuous_const (y := a⁻¹ * D.P.diag g)).mul
    (continuous_fst (Y := D.X))
  filter_upwards [h1.continuousAt.preimage_mem_nhds (hu.mem_nhds hy),
    h2.continuousAt.preimage_mem_nhds (K.property.2.mem_nhds hg)]
  rintro ⟨b',x'⟩ h' e'
  exact ⟨_,h',((proj_eq K _ _ b' a).mpr ⟨g,rfl,e'⟩).symm⟩

theorem neat_charts (nk : DefinedOver.LevelNeat K.val) (a : D.P.af) :
    IsLocalHomeomorph (proj D K a) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  let m := PointedDomain.mk D x
  let L : m.Level := ⟨_,K.property.conj a⁻¹⟩
  have n : DefinedOver.LevelNeat L.val := neat_conj K nk a
  obtain ⟨U,o,hx,h⟩ := no_collision m L n m.pt
  let V := Subtype.val '' U
  have ov : IsOpen V := (D.component_open x).isOpenMap_subtype_val _ o
  have cont : Continuous (proj D K a) :=
    (quotient D K).continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨V,ov.mem_nhds ⟨m.pt,hx,rfl⟩,.of_continuous_injective_isOpenMap
    (cont.comp continuous_subtype_val) ?_ ((open_double K a).comp ov.isOpenMap_subtype_val)⟩
  rintro ⟨_,u,hu,rfl⟩ ⟨_,v,hv,rfl⟩ he
  obtain ⟨g,e,ha⟩ := (proj_eq K u.val v.val a a).mp he
  have gm : g.val ∈ m.moves := (m.moves_iff (D.rationalLift g) u).mpr (e.symm ▸ v.property)
  have hg : g.val ∈ m.Gamma L := by
    apply (mem_Gamma _).mpr
    refine ⟨gm,g.property,?_⟩
    change a⁻¹ * D.P.diag g * a⁻¹⁻¹ ∈ K.val
    rwa [inv_inv]
  exact Subtype.ext (congrArg (Subtype.val : m.dom → D.X) (h _ hu _ hv _ hg (Subtype.ext ((act_val gm u).trans e))))

theorem charted_neat (P : Pink.Space D K) (nk : DefinedOver.LevelNeat K.val) : Charted P := by
  intro a x
  exact ((spaceHomeo P).isLocalHomeomorph.comp (neat_charts nk a)).isLocalHomeomorphOn

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.neat_charts
#print axioms JSP1045.PinkBridge.charted_neat
