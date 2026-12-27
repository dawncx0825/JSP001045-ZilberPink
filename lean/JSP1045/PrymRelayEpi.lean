import JSP1045.PrymTowerSection
import JSP1045.PrymOpenExpansion

/-! Specialize both moving charts at their prescribed origins.
The lower panel, restricted on the same chart as the new smoothing,
maps onto the original marked panel over a dense finite refinement. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open HallTile

private lemma anchor_inj {K J : Hall} {e : Pass J K} (pe : e.Principal) (pt : e.Pointed)
    (inj : Injective K.a.toRingHom) : Injective J.a.toRingHom := by
  obtain ⟨r,p⟩ := pe
  let := e.ψ.toAlgebra
  have := p.away
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj r y
  have e : K.a b = 0 := by
    have j := DFunLike.congr_fun pt.anchored b
    rw [← j]
    change J.a.toRingHom (algebraMap K.A J.A b) = 0
    rw [← hb,map_mul,hy,zero_mul]
  have h : b = 0 := inj (e.trans (map_zero _).symm)
  rw [h,map_zero] at hb
  exact (mul_eq_zero.mp hb).resolve_right (p.unit.pow n).ne_zero


variable {K H V J R : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e)
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {P : Panel 2 J m} {W : Panel 2 H n}

theorem specialize_epi (he : e.Principal) (pe : e.Pointed) (u : Pass J K) (pu : u.Pointed)
    (c : Pass R J) (pc : c.Pointed) {B : Hall} {v : Pass B H} (dv : DenseFinite v)
    (pv : v.Pointed) (inj : Injective B.a.toRingHom)
    {x : Pass R B} (hx : x.Principal) (px : x.Pointed)
    (π : (P.pull c).Map ((W.pull v).pull x)) (epi : π.Epi) :
    ∃ (T : Hall) (p : Pass T J) (g : Pass T A.S) (s : T.Mark)
      (S : Hall) (j : Pass S T) (a : Pass S H),
      p.Pointed ∧ p.Principal ∧ g.Pointed ∧ Injective (T.eval s) ∧
      (e.comp A.p).comp g = F.a.zero.comp (u.comp p) ∧
      j.Pointed ∧ (∃ q : Pass S R, p.comp j = c.comp q) ∧ Injective S.a.toRingHom ∧ DenseFinite a ∧ a.Pointed ∧
      ∃ π' : (P.pull (p.comp j)).Map (W.pull a), π'.Epi := by
  obtain ⟨T,p,g,s,S,q,j,π',pt,hp,gp,ds,eq,_,pq,hq,pj,sq,epi',_⟩ :=
    A.sections he pe u pu c pc π epi
  refine ⟨T,p,g,s,S,j,v.comp (x.comp q),pt,hp,gp,ds,eq,pj,⟨q,sq⟩,
    anchor_inj (hx.comp hq) (px.comp pq) inj,
    dv.comp (DenseFinite.principal (hx.comp hq)),pv.comp (px.comp pq),?_⟩
  rw [P.pull_comp,W.pull_comp,Panel.pull_comp]
  exact ⟨π',epi'⟩

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.specialize_epi
