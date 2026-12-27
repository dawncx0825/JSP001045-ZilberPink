import JSP1045.PinkCharts

/-! Projection of a connected domain and changes of local lifts. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Analytic
variable {D : Datum}

def sheet (K : D.Level) (a : D.P.af) (x : D.X) :
    ↥(connectedComponent x) → Double D K :=
  fun u => proj D K a u.val

theorem sheet_continuous (K : D.Level) (a : D.P.af) (x : D.X) :
    Continuous (sheet K a x) :=
  (quotient D K).continuous.comp (continuous_const.prodMk continuous_subtype_val)

theorem sheet_open (K : D.Level) (a : D.P.af) (x : D.X) :
    IsOpenMap (sheet K a x) :=
  (open_double K a).comp (D.component_open x).isOpenMap_subtype_val

theorem sheet_trans (K : D.Level) (a : D.P.af) (x : D.X)
    (u v : ↥(connectedComponent x)) (h : sheet K a x u = sheet K a x v) :
    ∃ α : ↥(connectedComponent x) → ↥(connectedComponent x),
      Continuous α ∧ sheet K a x ∘ α = sheet K a x ∧ α u = v := by
  let m := PointedDomain.mk D x
  obtain ⟨g,e,hg⟩ := (proj_eq K u.val v.val a a).mp h
  have gm : g.val ∈ m.moves :=
    (m.moves_iff (D.rationalLift g) u).mpr (e.symm ▸ v.property)
  refine ⟨m.act g.val,m.cont_act g.val,?_,Subtype.ext ((act_val gm u).trans e)⟩
  funext z
  exact ((proj_eq K z.val (m.act g.val z).val a a).mpr
    ⟨g,(act_val gm z).symm,hg⟩).symm

theorem sheet_transition (K : D.Level) (a b : D.P.af) (x y : D.X)
    (u : ↥(connectedComponent x)) (h : sheet K a x u = proj D K b y) :
    ∃ t : D.X → ↥(connectedComponent x), HolIsoAt t y ∧ t y = u ∧
      ∀ᶠ z in 𝓝 y, sheet K a x (t z) = proj D K b z := by
  obtain ⟨g,e,hg⟩ := (proj_eq K y u.val b a).mp h.symm
  let w := D.rationalLift g
  let F (z : D.X) := w • z
  have e' : F y = u.val := e
  have iso : HolIsoAt F y :=
    ⟨D.hol_act w y, (fun z => w⁻¹ • z), D.hol_act w⁻¹ _,
      .of_forall (fun z => inv_smul_smul w z), .of_forall (fun z => smul_inv_smul w z)⟩
  have i := HolIsoAt.subtype_val (p := u) ((D.component_open x).mem_nhds u.property)
  obtain ⟨r,_,l,k⟩ := i.exists_inverse
  have ir : HolIsoAt r (F y) := by rw [e']; exact i.symm l
  refine ⟨r ∘ F,ir.comp iso, congrArg r e' |>.trans l.eq_of_nhds,?_⟩
  have ht : Tendsto F (𝓝 y) (𝓝 u.val) := e' ▸ iso.holAt.continuousAt.tendsto
  filter_upwards [ht.eventually k] with z hz
  exact ((proj_eq K z (r (F z)).val b a).mpr ⟨g,hz.symm,hg⟩).symm

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.sheet_continuous
#print axioms JSP1045.PinkBridge.sheet_open
#print axioms JSP1045.PinkBridge.sheet_trans
#print axioms JSP1045.PinkBridge.sheet_transition
