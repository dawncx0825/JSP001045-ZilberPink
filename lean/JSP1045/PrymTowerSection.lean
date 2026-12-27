import JSP1045.PrymTowerStar

/-! Two nested restrictions. The smaller moving-node family is
a principal open of its own marked chart. The final specialization
still has the original forgetful epimorphism with the same Betti
matrix on a principal open containing its prescribed origin. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {K V J R : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e)
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {P : Panel 2 J m} {W : Panel 2 R n}

theorem sections (he : e.Principal) (pe : e.Pointed) (u : Pass J K) (pu : u.Pointed)
    (c : Pass R J) (pc : c.Pointed) (π : (P.pull c).Map W) (epi : π.Epi) :
    ∃ (T : Hall) (p : Pass T J) (g : Pass T A.S) (s : T.Mark)
      (H : Hall) (q : Pass H R) (j : Pass H T)
      (π' : ((P.pull p).pull j).Map (W.pull q)),
      p.Pointed ∧ p.Principal ∧ g.Pointed ∧ Injective (T.eval s) ∧
      (e.comp A.p).comp g = F.a.zero.comp (u.comp p) ∧
      (∀ i, ((e.comp A.p).comp g).ψ (F.a.coord i) = 0) ∧
      q.Pointed ∧ q.Principal ∧ j.Pointed ∧ p.comp j = c.comp q ∧
      π'.Epi ∧ π'.β = π.β := by
  let := GeometricPeriods.Tin.of_prerequisites
  obtain ⟨T,p,g,pt,hp,gp,eq,_,zero⟩ := A.return_over F e he pe u pu
  obtain ⟨s,inj⟩ := T.dense_loc_injective.nonempty
  obtain ⟨H,q,pq,pr,j,pj,sq⟩ := Around.factor pt hp c pc
  refine ⟨T,p,g,s,H,q,j,?_⟩
  rw [← P.pull_comp,sq,P.pull_comp]
  exact ⟨π.pull q,pt,hp,gp,inj,eq,zero,pq,pr,pj,rfl,epi,rfl⟩

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.sections
