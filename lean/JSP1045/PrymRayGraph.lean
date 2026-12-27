import JSP1045.PrymRayAction
import JSP1045.PrymRayShrink
import JSP1045.PrymLocalQuotient

/-! From local compatibility on a generic ray to every route on the
finite étale refinement of an arbitrary specialization. The graph at
either endpoint need only be matched by analytic paths of markings. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.Ray
open Matrix Function Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent
local notation "K" => ℚ_[2]

variable [Current] {H U T : Hall} {E : Edge H.A U.A}
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : ArithmeticSystem 2 U m) (g : Pass T H)

abbrev AlongAt (g : Pass T H) (E : Edge H.A U.A) (s : T.Mark) :=
  At (U := U) (H := H) E (g.lift s)

def along {s t : T.Mark} (a : AlongAt g E s) (b : AlongAt g E t)
    (r : T.Route (T.loc s) (T.loc t)) :=
  move B (g.lift s) (g.lift t) a b (g.sendLift s t r)

lemma along_trans {s t u : T.Mark} (a : AlongAt g E s) (b : AlongAt g E t)
    (c : AlongAt g E u) (r : T.Route (T.loc s) (T.loc t)) (q : T.Route (T.loc t) (T.loc u)) :
    along B g a c (r.trans q) = along B g b c q * along B g a b r := by
  have eq : g.sendLift s u (r.trans q) = (g.sendLift s t r).trans (g.sendLift t u q) :=
    g.toHom.send_trans _ (g.loc_lift t).symm _ r q
  unfold along
  rw [eq,trans B _ _ _ a b c]

variable {s : T.Mark} (b : AlongAt g E s) (Q : ArithmeticSystem 2 T n)
    (D : Submodule K (m → K)) (β : Matrix n m K)
    (G : ∀ t : T.Mark, AlongAt g E t → (m → K) → (n → K) → Prop)

lemma route_pair
    {t u : T.Mark} (a : AlongAt g E t) (c : AlongAt g E u)
    (F G : (m → K) → (n → K) → Prop)
    (source : ∀ v w, F ((along B g b a (track s t)).val *ᵥ v) w ↔
      v ∈ D ∧ β *ᵥ v = w)
    (target : ∀ v w, G ((along B g b c (track s u)).val *ᵥ v) w ↔
      v ∈ D ∧ β *ᵥ v = w)
    (r : T.Route (T.loc t) (T.loc u))
    (ok : SliceAction.compatible D β Q (action B g s b) (close s r)) :
    ∀ v w, F v w → G ((along B g a c r).val *ᵥ v) ((Q.tr t u r).val *ᵥ w) := by
  let q := close s r
  have slide : q.trans (track s u) = (track s t).trans r := by
    unfold q close
    rw [Site.FPath.trans_assoc _ (track u s),track_trans,track_self,Site.FPath.trans_refl]
  have transport : along B g b c (track s u) * action B g s b q =
      along B g a c r * along B g b a (track s t) := by
    change along B g b c (track s u) * along B g b b q = _
    rw [← along_trans,slide,along_trans B g b a c]
  have pull : Q.tr s s q = Q.tr t u r := by
    unfold q close
    rw [Q.tr_trans s u s,Q.tr_trans s t u]
    simp only [track,Q.tr_sail,one_mul,mul_one]
  intro v w hv
  obtain ⟨x,rfl⟩ := mulVec_surjective_iff_isUnit.mpr (along B g b a (track s t)).isUnit v
  obtain ⟨hx,rfl⟩ := (source x w).mp hv
  rw [mulVec_mulVec,← Units.val_mul,← transport,Units.val_mul,← mulVec_mulVec,target,← pull]
  exact ok x hx

theorem refine_graph (paths : ∀ t a v w, G t a ((along B g b a (track s t)).val *ᵥ v) w ↔
    v ∈ D ∧ β *ᵥ v = w)
    (h : ∀ᶠ r in 𝓝 (1 : T.Route (T.loc s) (T.loc s)),
      SliceAction.compatible D β Q (action B g s b) r)
    {J : Hall} (j : Pass J T) :
    ∃ (L : Hall) (f : Pass L J), f.ψ.Etale ∧ f.ψ.Finite ∧ f.lift L.zero = J.zero ∧
      Surjective f.lift ∧ ∀ t u (a : AlongAt g E ((j.comp f).lift t))
        (c : AlongAt g E ((j.comp f).lift u)) (r : L.Route (L.loc t) (L.loc u)) v w,
        G _ a v w → G _ c ((along B g a c ((j.comp f).sendLift t u r)).val *ᵥ v)
          (((Q.pull (j.comp f)).tr t u r).val *ᵥ w) := by
  obtain ⟨L,f,et,fin,pt,sur,hp⟩ := shrink s _ h j
  exact ⟨L,f,et,fin,pt,sur,fun t u a c r =>
    route_pair B g b Q D β a c (G _ a) (G _ c) (paths _ a) (paths _ c)
      ((j.comp f).sendLift t u r) (hp t u r)⟩

def based {L : Hall} (f : Pass L T) {t : T.Mark} (e : f.lift L.zero = t)
    (r : L.Anchor) : T.Route (T.loc t) (T.loc t) :=
  f.send ((f.loc_lift _).symm.trans (congrArg T.loc e))
    ((f.loc_lift _).symm.trans (congrArg T.loc e)) r

theorem refine_anchor (h : ∀ᶠ r in 𝓝 (1 : T.Route (T.loc s) (T.loc s)),
      SliceAction.compatible D β Q (action B g s b) r)
    {J : Hall} (j : Pass J T) (a : AlongAt g E (j.lift J.zero))
    (F : (m → K) → (n → K) → Prop)
    (path : ∀ v w, F ((along B g b a (track s (j.lift J.zero))).val *ᵥ v) w ↔
      v ∈ D ∧ β *ᵥ v = w) :
    ∃ (L : Hall) (f : Pass L J) (pt : f.lift L.zero = J.zero), f.ψ.Etale ∧ f.ψ.Finite ∧
      Surjective f.lift ∧ ∀ (r : L.Anchor) v w, F v w →
        F ((along B g a a (based (j.comp f) (congrArg j.lift pt) r)).val *ᵥ v)
          (((Q.pull (j.comp f)).onAnchor r).val *ᵥ w) := by
  obtain ⟨L,f,et,fin,pt,sur,hp⟩ := shrink s _ h j
  refine ⟨L,f,pt,et,fin,sur,fun r => ?_⟩
  have mov (t : T.Mark) (e : (j.comp f).lift L.zero = t) :
      SliceAction.compatible D β Q (action B g s b) (close s (based (j.comp f) e r)) ∧
        Q.tr t t (based (j.comp f) e r) = (Q.pull (j.comp f)).onAnchor r := by
    subst t
    exact ⟨hp L.zero L.zero r,rfl⟩
  obtain ⟨ok,y⟩ := mov (j.lift J.zero) (congrArg j.lift pt)
  rw [← y]
  exact route_pair B g b Q D β a a F F path path _ ok

end JSP1045.Prym.Ray
#print axioms JSP1045.Prym.Ray.refine_graph
#print axioms JSP1045.Prym.Ray.refine_anchor
