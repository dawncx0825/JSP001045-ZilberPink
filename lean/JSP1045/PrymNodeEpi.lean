import JSP1045.PrymNodeEtale
import JSP1045.PrymNodeMap

/-! Restriction of the actual universal panel to the central section
surjects onto the original marked panel. Extra nodes are forgotten
after the restriction. -/
noncomputable section
set_option maxHeartbeats 450000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open HallTile BettiFrame BettiFrame.Family Central

variable {K V : Hall} {I : Type} [Finite I] [Nontrivial I] {X : SNC K.A}
    {z : I → (SFT.base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    {n l : Type} [Fintype n] [Fintype l] [DecidableEq n] [DecidableEq l]
    {W : Panel 2 K n} {m : Marking K n (X.U.markCell z) 1}
    {d : Basis n K.A ((X.U.markCell z).HN 1)}
    (e : Pass V F.a.J) {Y : SNC V.A} {D : SchFT V.A} (r : Cart (Sp.map e.ψ) Y.U F.Z.U)
    {u : D ⟶ Y.U} {k : Marking V l (Cell.pair u) 1}
    {d' : Basis l V.A ((Cell.pair u).HN 1)} {P : Panel 2 V l}

omit [Finite I] [Nontrivial I] in
lemma landing (he : e.Principal) (pe : e.Pointed) :
    ∃ (H : Hall) (g : Pass H V), g.Pointed ∧
      (F.a.proj.comp (e.comp g)).Principal ∧ ∀ i, (e.comp g).ψ (F.a.coord i) = 0 := by
  let := GeometricPeriods.Tin.of_prerequisites
  obtain ⟨H,q,hq,pq,g,pg,eq⟩ := Around.factor pe he F.a.zero F.a.zero_pt
  refine ⟨H,g,pg,?_,?_⟩
  · rw [eq,← Pass.comp_assoc,F.a.retract,Pass.id_comp]
    exact pq
  · intro i
    rw [eq]
    change q.ψ (F.a.zero.ψ (F.a.coord i)) = 0
    rw [F.a.zero_coord,map_zero]

theorem special_epi [Etale D.π] [IsProjective D.π] (Q : F.Split)
    (t : Cart (Sp.map e.ψ) D (nodes (X := F.Z.U) Q F.regular))
    (ht : t.Comm r u (glue Q F.regular)) (he : e.Principal) (pe : e.Pointed)
    (inj : Injective K.a.toRingHom) (iz : Injective z) (target : m.DefinesPeriodFrame d W)
    (src : k.DefinesPeriodFrame d' P) :
    Nontrivial (D.pt (V.seat V.a)) ∧
    ∃ (H : Hall) (g : Pass H V) (p : (P.pull g).Map (W.pull (F.a.proj.comp (e.comp g)))),
      g.Pointed ∧ (F.a.proj.comp (e.comp g)).Principal ∧
      (∀ i, (e.comp g).ψ (F.a.coord i) = 0) ∧ p.Epi := by
  obtain ⟨H,g,pg,pr,van⟩ := F.landing e he pe
  obtain ⟨R,B,b,a,c,sm,proj,hb⟩ := base_node Y u g
  have et := MorphismProperty.of_isPullback (P := @Etale) c.pb (inferInstance : Etale D.π)
  have sq : Sp.map g.ψ ≫ Sp.map e.ψ = Sp.map (e.comp g).ψ := (Sp.map_comp ..).symm
  let ar := (a.comp r).cast sq
  let ct := (c.comp t).cast sq
  obtain ⟨y,hy⟩ := F.initial_marks (e.comp g) ar Q b ct ((hb.trans ht).cast sq) van
  let q := F.a.proj.comp (e.comp g)
  have pq : q.Pointed := F.a.proj_pt.comp (pe.comp pg)
  have iy : Injective ((markMap y).an (H.seat H.a)) := by
    have i := separate (F.ambient (e.comp g) ar) pq hy inj iz
    rw [← markMap_comp] at i
    exact fun _ _ h => i (congrArg (b.an (H.seat H.a)) h)
  have nt : Nontrivial (B.pt (H.seat H.a)) := (iy.comp (markPt _ I).injective).nontrivial
  have eq := g.toHom.seatOfEq pg.anchored
  refine ⟨(c.ptEquiv' eq).injective.nontrivial,?_⟩
  obtain ⟨l',f,fr⟩ := pull_any (Y := Cell.pair b) (node_compatible Y u) src g
    (Along.isCart_pairCart hb)
  have := IsProjective.isProper B.π
  have : B.X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from B.π];infer_instance⟩
  have : DiscreteTopology (B.pt (H.seat (H.loc H.zero))) :=
    ((cover B).covering (H.seat (H.loc H.zero))).discreteTopology_fiber
  rw [← H.loc_zero] at iy
  obtain ⟨p,hp⟩ := framed_forget target fr q (F.ambient (e.comp g) ar) y hy iy
  exact ⟨H,g,p,pg,pr,van,hp⟩

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.special_epi
