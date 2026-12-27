import JSP1045.PrymNodeSquare

/-! The same inverse frame works on both sheets. The scalar multiplying
the root in the equation of a neck changes sign on the second sheet. -/
noncomputable section
set_option maxHeartbeats 265000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Neck
local notation "D" => ℂ × ℂ
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C)

lemma flip_proj : F.flip.hom ≫ F.D.p ≫ F.q = F.D.p ≫ F.q := by
  change F.D.universal.deck ≫ F.D.p ≫ F.q = _
  rw [← Category.assoc,F.D.universal.deck_p]

lemma flip_scaled (v : X.X.Raw) (x : F.D.Y.pt ℂ) :
    (F.totalFlip x).eval (F.scaledRoot v) = -x.eval (F.scaledRoot v) := by
  change (F.D.universal.deck.pt x).eval _ = _
  have p : F.D.universal.deck.rawMap (F.D.p.rawMap (F.q.rawMap v)) =
      F.D.p.rawMap (F.q.rawMap v) := by
    rw [← RingHom.comp_apply,← Hom.comp_rawMap,F.D.universal.deck_p]
  rw [pt.eval_pt,scaledRoot,map_mul,p,F.D.universal.deck_y,mul_neg,map_neg]

variable {F} {v : X.X.Raw} {T : D → F.D.Y.pt ℂ} {k : D → ℂ}

def Framed (F : WholeCover W u C) (T : D → F.D.Y.pt ℂ) (v : X.X.Raw) : Prop :=
  (L⁻¹).RegAt (F.q (F.D.p (T 0).support)) v ∧ IsUnit v

lemma Framed.flip (h : F.Framed T v) : F.Framed (F.totalFlip ∘ T) v := by
  refine ⟨?_,h.2⟩
  change (L⁻¹).RegAt (((F.D.p ≫ F.q).pt (F.flip.hom.pt (T 0))).support) v
  erw [← pt.pt_comp,F.flip_proj]
  exact h.1

structure NeckFrame (F : WholeCover W u C) (T : D → F.D.Y.pt ℂ)
    (v : X.X.Raw) (k : D → ℂ) : Prop where
  frame : F.Framed T v
  invariant : k ∈ invariants
  unit : k 0 ≠ 0
  root : ∀ᶠ z in 𝓝 0, z.1-z.2 = k z * (T z).eval (F.scaledRoot v)

lemma NeckFrame.flip (h : F.NeckFrame T v k) : F.NeckFrame (F.totalFlip ∘ T) v (-k) := by
  refine ⟨h.frame.flip,invariants.neg_mem h.invariant,neg_ne_zero.mpr h.unit,?_⟩
  filter_upwards [h.root] with z hz
  erw [Function.comp_apply,F.flip_scaled,Pi.neg_apply,neg_mul_neg,hz]

open scoped unitInterval
theorem PathRoot.neckFrame {q : ℂ × I → (Sp C.Y.A).pt ℂ} {x : F.curve.X.pt ℂ}
    {c : Near.Vary.BridgeChart F.totalTime F.curve.π.pt q F.totalFlip x}
    (h : F.PathRoot c) : ∃ v k, F.NeckFrame (c.lift 1) v k := by
  obtain ⟨v,k,hv,iv,hk,nk,sk,r⟩ := h.frame
  refine ⟨v,k,⟨?_,iv⟩,⟨hk,sk⟩,nk,r⟩
  rw [c.center]
  exact hv

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.PathRoot.neckFrame
#print axioms JSP1045.Prym.WholeCover.NeckFrame.flip
