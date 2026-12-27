import JSP1045.PrymNodeVertical

/-! Motion in the actual split double cover. We allow a further
principal localization over the central anchor before taking loops. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Set SFT
open OAI.NumberTheory.Transcendence Betti Analytic
open PeriodBounds.MarkedSystems Central

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)

abbrev sectionU := F.Z.j.hom.rawMap F.m.s
abbrev lineU := F.Z.j.hom.lineMap F.m.L
abbrev Split := DoubleCover F.lineU (F.sectionU^2)
lemma regular : F.lineU.Reg F.sectionU := F.m.transverse.sr.pull _

lemma open_eq : F.sectionU = restriction F.b.U F.a.loc (X.j.hom.rawMap M.m.s)
    (X.j.hom.rawMap (M.m.D.eval M.c)) (X.j.hom.rawMap (M.m.D.eval M.d)) := by
  have h (s : X.bar.X.Raw) : F.Z.j.hom.rawMap (F.b.bar.hom.rawMap s) =
      F.b.U.hom.rawMap (X.j.hom.rawMap s) := by
    rw [← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,F.b.comm.eq,Scheme.Hom.comp_rawMap]
    rfl
  rw [sectionU,F.equation,map_add,map_add,map_mul,map_mul,h,h,h,
    ← Scheme.Hom.comp_spCoord,← Scheme.Hom.comp_spCoord,F.Z.j.over]
  rfl

variable (e : Pass V F.a.J) {Y D : SchFT V.A} (r : Cart (Sp.map e.ψ) Y F.Z.U)

def ambient : Cart (Sp.map (F.a.proj.comp e).ψ) Y X.U :=
  (r.comp F.b.U).cast (Sp.map_comp ..).symm

lemma local_eq : r.hom.rawMap F.sectionU = restriction (F.ambient e r) (F.a.loc.comp e)
    (X.j.hom.rawMap M.m.s) (X.j.hom.rawMap (M.m.D.eval M.c))
      (X.j.hom.rawMap (M.m.D.eval M.d)) := by
  rw [F.open_eq,restriction,map_add,map_add,map_mul,map_mul,← Scheme.Hom.comp_spCoord,
    ← Scheme.Hom.comp_spCoord,r.over,Scheme.Hom.spCoord_comp_map,Scheme.Hom.spCoord_comp_map]
  simp only [restriction,ambient,Cart.cast_hom,Cart.comp_hom,Scheme.Hom.comp_rawMap,
    RingHom.comp_apply,Pass.comp_toHom,Hom.comp_ψ]

theorem sweeps (Q : F.Split) (u : D ⟶ Y) [IsPreimmersion u.hom]
    (t : Cart (Sp.map e.ψ) D (nodes (X := F.Z.U) Q F.regular))
    (ht : t.Comm r u (glue Q F.regular)) (he : e.Principal) (pe : e.Pointed)
    [PathConnectedSpace (X.U.pt (K.seat K.a))] [Nontrivial (D.pt (V.seat V.a))] :
    Sweeps (F.ambient e r) u V.seat V.a := by
  have hz := (glue_exact (X := F.Z.U) Q F.regular).pull ht
  rw [F.local_eq e r] at hz
  apply vertical (F.ambient e r) u M.m.transverse.sr (M.m.D.reg M.hc)
    (M.m.D.reg M.hd) M.sep (F.a.open_eq.principal.comp he) (F.a.marked.comp pe) _ hz
  rw [Pass.comp_toHom,F.a.proj_eq]
  rfl

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.sweeps
