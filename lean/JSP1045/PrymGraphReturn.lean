import JSP1045.PrymPointFixed
import JSP1045.PrymRayTransport

/-! Any rational collection of graph classes at one generic mark
is fixed near the identity at every specialization, in the original
Betti marking. This does not require the specialized mark to be generic. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Matrix Module Filter Function _root_.Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
local notation "K" => ℚ_[2]
local notation "ρ" => algebraMap ℚ K

variable {H J : Hall} {s : H.Mark} {m n : Type} [Fintype n] [DecidableEq n]
    {D X : SchFT H.A} {u : D ⟶ X} {k : Marking H n (Cell.pair u) 1}
    {Y : ArithmeticSystem 2 H n}

def GraphColumns (k : Marking H n (Cell.pair u) 1) (s : H.Mark) (γ : Matrix n m ℚ) : Prop :=
  ∀ j, forgetB _ _ _ u ((k.b s).equivFun.symm (γ.col j)) = 0

theorem graph_columns [AlgebraicGeometry.Etale D.π] [IsProjective D.π]
    (e : k.DefinesArithmeticTransport Y) (inj : Injective (H.eval s))
    {γ : Matrix n m ℚ} (h : GraphColumns k s γ) :
    ∀ᶠ r in 𝓝 (1 : H.Route (H.loc s) (H.loc s)),
      (Y.tr s s r).val * γ.map ρ = γ.map ρ := by
  filter_upwards [fix_graph e inj] with r hr
  apply Matrix.ext
  intro i j
  have a := hr _ (h j)
  rw [LinearEquiv.apply_symm_apply] at a
  exact congrFun a i

theorem graph_specialize (Y : ArithmeticSystem 2 H n)
    {γ : Matrix n m K} (h : ∀ᶠ r in 𝓝 (1 : H.Route (H.loc s) (H.loc s)),
      (Y.tr s s r).val * γ = γ) (f : Pass J H) (t : J.Mark) :
    ∀ᶠ r in 𝓝 (1 : J.Route (J.loc t) (J.loc t)),
      ((Y.pull f).tr t t r).val * γ = γ := by
  let a := Ray.track s (f.lift t)
  let c := fun r => (a.trans (f.sendLift t t r)).trans a.symm
  have hc : Continuous c := Site.FPath.continuous_trans.comp
    ((Site.FPath.continuous_trans.comp
      (continuous_const.prodMk (f.toHom.continuous_send (f.loc_lift t).symm (f.loc_lift t).symm))).prodMk continuous_const)
  have z : f.sendLift t t 1 = 1 := by
    have b := f.toHom.send_dock (f.loc_lift t).symm (f.loc_lift t).symm rfl
    rw [J.dock_rfl,H.dock_rfl] at b
    exact b
  have e : c 1 = 1 := by
    unfold c
    rw [z,show (1 : H.Route (H.loc (f.lift t)) (H.loc (f.lift t))) = .refl _ from rfl,
      Site.FPath.trans_refl,Site.FPath.trans_symm]
    rfl
  have w := hc.tendsto 1
  rw [e] at w
  filter_upwards [w.eventually h] with r hr
  have tr : Y.tr s (f.lift t) a = 1 := Y.tr_sail _ _ _
  simpa only [c,Y.tr_trans s (f.lift t) s,Y.tr_trans s (f.lift t) (f.lift t),
    Y.tr_symm,tr,inv_one,one_mul,mul_one,ArithmeticSystem.pull_tr] using hr

end JSP1045.Prym
#print axioms JSP1045.Prym.graph_columns
#print axioms JSP1045.Prym.graph_specialize
