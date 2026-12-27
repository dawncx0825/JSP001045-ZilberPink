import JSP1045.PrymRayTransport
import JSP1045.LevelCover

/-! A test on arithmetic loops near the identity at an arbitrary
mark can be enforced on all routes after specializing and passing
to a pointed finite étale cover of the smaller family. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Ray
open AlgebraicGeometry Function Filter _root_.Topology OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems

variable {H J : Hall}

lemma track_trans (s t u : H.Mark) : (track s t).trans (track t u) = track s u := by
  have r (x y : H.Mark) : (H.rope x).trans (track x y) = H.rope y := H.rope_sail _
  have e (x y : H.Mark) : (H.rope x).symm.trans (H.rope y) = track x y := by
    rw [← r x y,← Site.FPath.trans_assoc,Site.FPath.symm_trans,Site.FPath.refl_trans]
  rw [← e s t,← e s u,Site.FPath.trans_assoc,r]

lemma track_symm (s t : H.Mark) : (track s t).symm = track t s := by
  rw [← Site.FPath.trans_refl (track s t).symm,← track_self (s := s),
    ← track_trans s t s,← Site.FPath.trans_assoc,Site.FPath.symm_trans,Site.FPath.refl_trans]

lemma track_send (f : Pass J H) (u v : J.Mark) :
    f.sendLift u v (track u v) = track (f.lift u) (f.lift v) := by
  unfold track
  rw [f.sendLift_sail]
  exact congrArg (fun p : Path.Homotopic.Quotient (f.lift u) (f.lift v) => H.sail (p.map H.loc))
    (Subsingleton.elim _ _)

def close (s : H.Mark) {u v : H.Mark} (r : H.Route (H.loc u) (H.loc v)) : H.Route (H.loc s) (H.loc s) :=
  ((track s u).trans r).trans (track v s)

lemma send_close (f : Pass J H) (s : J.Mark) {u v : J.Mark} (r : J.Route (J.loc u) (J.loc v)) :
    f.sendLift s s (close s r) = close (f.lift s) (f.sendLift u v r) := by
  have aux (x y z : J.Mark) (p : J.Route (J.loc x) (J.loc y)) (q : J.Route (J.loc y) (J.loc z)) :
      f.sendLift x z (p.trans q) = (f.sendLift x y p).trans (f.sendLift y z q) :=
    f.toHom.send_trans _ (f.loc_lift y).symm _ p q
  rw [close,aux s v s,aux s u v,track_send,track_send]
  rfl

lemma close_close (s t : H.Mark) {u v : H.Mark} (r : H.Route (H.loc u) (H.loc v)) :
    close s (close t r) = close s r := by
  unfold close
  rw [← Site.FPath.trans_assoc,← Site.FPath.trans_assoc,track_trans,
    Site.FPath.trans_assoc _ (track v t),track_trans]

private lemma shrink_base (P : H.Anchor → Prop) (h : ∀ᶠ r in 𝓝 1, P r) :
    ∃ (J : Hall) (f : Pass J H), f.ψ.Etale ∧ f.ψ.Finite ∧ f.lift J.zero = H.zero ∧
      Surjective f.lift ∧ ∀ r : J.Anchor, P (close H.zero (f.sendLift J.zero J.zero r)) := by
  have hp : {r | P r} ∈ 𝓝 (1 : H.Anchor) := h
  obtain ⟨A,_,_,_,_,a,ha⟩ := Site.FPath.nhds_basis_sol (1 : H.Anchor) hp
  let b := EtalePathAction.read (H.loc H.zero).toRingHom a
  obtain ⟨J,f,g,et,fin,pt,hg,eq⟩ := finite_pass b
  refine ⟨J,f,et,fin,pt,f.onto et fin,fun r => ?_⟩
  have fix (s : H.Mark) (x : Sol (H.loc s).toRingHom A) (e : f.lift J.zero = s)
      (w : J.a.toRingHom.comp g = x.toRingHom) :
      (close s (f.sendLift J.zero J.zero r)).sol x = x := by
    subst s
    let y : Sol (J.loc J.zero).toRingHom J.A := ⟨(J.loc J.zero).toRingHom,fun _ => rfl⟩
    have ey : r.sol y = y := Sol.ext fun i => (r.sol y).commutes i
    have ex : x.toRingHom = y.toRingHom.comp g := by
      change _ = (J.loc J.zero).toRingHom.comp g
      rw [J.loc_zero,w]
    have z := f.sol_send (f.loc_lift J.zero).symm (f.loc_lift J.zero).symm g hg r x y ex
    rw [ey,← ex] at z
    rw [close,track_self,Site.FPath.refl_trans,Site.FPath.trans_refl]
    exact Sol.ext (RingHom.congr_fun z)
  apply ha
  apply (EtalePathAction.read (H.loc H.zero).toRingHom).injective
  refine (EtalePathAction.sol_read (x := (H.loc H.zero).toRingHom)
    (y := (H.loc H.zero).toRingHom) _ a).symm.trans ((fix _ b pt eq).trans ?_)
  exact congrArg (EtalePathAction.read (H.loc H.zero).toRingHom) (DFunLike.congr_fun Site.FPath.trSol_refl a).symm

theorem shrink (s : H.Mark) (P : H.Route (H.loc s) (H.loc s) → Prop)
    (h : ∀ᶠ r in 𝓝 1, P r) (j : Pass J H) :
    ∃ (T : Hall) (f : Pass T J), f.ψ.Etale ∧ f.ψ.Finite ∧ f.lift T.zero = J.zero ∧
      Surjective f.lift ∧ ∀ u v (r : T.Route (T.loc u) (T.loc v)),
        P (close s ((j.comp f).sendLift u v r)) := by
  let c := fun r : J.Anchor => close s (j.sendLift J.zero J.zero r)
  have hc : Continuous c := Site.FPath.continuous_trans.comp
    ((Site.FPath.continuous_trans.comp (continuous_const.prodMk
      (j.toHom.continuous_send (j.loc_lift J.zero).symm (j.loc_lift J.zero).symm))).prodMk
        continuous_const)
  have e : c 1 = 1 := by
    change close s (j.sendLift J.zero J.zero (.refl _)) = _
    rw [← track_self,track_send,close,track_trans,track_trans,track_self]
    rfl
  have t := hc.tendsto 1
  rw [e] at t
  obtain ⟨T,f,et,fin,pt,sur,hp⟩ := shrink_base (fun r => P (c r)) (t.eventually h)
  refine ⟨T,f,et,fin,pt,sur,fun u v r => ?_⟩
  have z := hp (close T.zero r)
  unfold c at z
  rw [send_close f,close_close,send_close j,close_close] at z
  rw [Pass.comp_sendLift]
  exact z

end JSP1045.Prym.Ray
#print axioms JSP1045.Prym.Ray.shrink
