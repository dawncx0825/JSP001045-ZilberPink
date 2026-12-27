import JSP1045.PrymNodeEpi

/-! Retaining a prescribed central subfamily. A single common pointed
principal open suffices, both for the original base and for its marked
specialization. The two original branch equations are recovered there. -/
noncomputable section
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {K V J : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)

theorem landing_over (e : Pass V F.a.J) (he : e.Principal) (pe : e.Pointed)
    (j : Pass J K) (pj : j.Pointed) :
    ∃ (H : Hall) (p : Pass H J) (g : Pass H V),
      p.Pointed ∧ p.Principal ∧ g.Pointed ∧
      e.comp g = F.a.zero.comp (j.comp p) ∧ F.a.proj.comp (e.comp g) = j.comp p ∧
      ∀ i, (e.comp g).ψ (F.a.coord i) = 0 := by
  let := GeometricPeriods.Tin.of_prerequisites
  obtain ⟨H,p,hp,pr,g,pg,h⟩ := Around.factor pe he (F.a.zero.comp j) (F.a.zero_pt.comp pj)
  rw [Pass.comp_assoc] at h
  refine ⟨H,p,g,hp,pr,pg,h,?_,?_⟩
  · rw [h,← Pass.comp_assoc,F.a.retract,Pass.id_comp]
  · intro i
    rw [h]
    change (j.comp p).ψ (F.a.zero.ψ (F.a.coord i)) = 0
    rw [F.a.zero_coord,map_zero]

theorem recover (q : Pass V F.a.J) (hq : ∀ i, q.ψ (F.a.coord i) = 0)
    {A : Scheme.{0}} (u : A ⟶ F.Z.bar.X) (v : A ⟶ Sp V.A)
    (h : u ≫ F.Z.bar.π = v ≫ Sp.map q.ψ) :
    u.rawMap F.m.s = (u ≫ F.b.bar.hom).rawMap M.m.s ∧
    u.rawMap F.m.h = (u ≫ F.b.bar.hom).rawMap M.m.h := by
  have eq (i) : u.rawMap (F.Z.bar.π.spCoord (F.a.coord i)) = 0 := by
    rw [← Scheme.Hom.comp_spCoord,h,Scheme.Hom.spCoord_comp_map,hq,map_zero]
  rw [F.equation,F.auxiliary,map_add,map_add,map_mul,map_mul,eq,eq,
    mul_zero,mul_zero,add_zero,add_zero,Scheme.Hom.comp_rawMap]
  exact ⟨rfl,rfl⟩

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.landing_over
#print axioms JSP1045.Prym.NodeOrbit.Family.recover
