import JSP1045.PrymActualPuncture
import JSP1045.PrymActualAxis

/-! The generic time divisor projects dominantly to the base of the
original marked curve. No assumption on a chosen special fiber is needed. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Function Central WholeCover

variable {K : Hall} {X : SNC K.A} {I : Type} {z : I → (base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N)
    {b : (Sp (MvPolynomial Z.C.ι Z.J.E)).pt ℂ}
    {y : Z.C.forget.An b}

lemma face_injective (inj : Injective K.a.toRingHom)
    (ker : ∀ x, y.val.toRingHom x = 0 ↔ Z.C.t ∣ x) :
    Injective ((Z.pointAt y).toRingHom.comp Z.g.ψ) := by
  have faithful : Injective (Z.u.ψ.comp Z.g.ψ) := by
    intro x x' he
    apply inj
    exact (DFunLike.congr_fun Z.pg.anchored x).symm.trans
      (((DFunLike.congr_fun Z.point.anchored (Z.g.ψ x)).symm.trans
        ((congrArg Z.J.a he).trans (DFunLike.congr_fun Z.point.anchored (Z.g.ψ x')))).trans
        (DFunLike.congr_fun Z.pg.anchored x'))
  obtain ⟨j,eq,t,_⟩ := Z.C.reach 1 one_ne_zero
  rw [pointAt,facePt,Sp.map_pt,Sp.toRingHom_pt]
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let w := (Z.u.ψ.comp Z.g.ψ) x
  obtain ⟨a,ha⟩ := (ker (Z.C.x.ψ w)).mp hx
  have h : w = j.ψ (Z.C.x.ψ w) := RingHom.congr_fun (congrArg Hom.ψ eq.symm) w
  apply faithful
  rw [map_zero]
  change w = 0
  rw [h,ha,map_mul,t,zero_mul]

lemma face_separate [Finite I] (inj : Injective K.a.toRingHom) (iz : Injective z)
    (ker : ∀ x, y.val.toRingHom x = 0 ↔ Z.C.t ∣ x) :
    Injective ((markMap Z.w).an (Z.pointAt y)) := by
  let t := Z.pointAt y
  intro x v e
  obtain ⟨i,rfl⟩ := (markPt t I).surjective x
  obtain ⟨j,rfl⟩ := (markPt t I).surjective v
  change (markMap Z.w).pt (markPt t I i) = (markMap Z.w).pt (markPt t I j) at e
  rw [markMap_pt,markMap_pt] at e
  have eq := congrArg (fun q => q.val.hom) (congrArg Z.a.U.pt e)
  rw [(Z.marks i).pt,(Z.marks j).pt] at eq
  change (t.hom ≫ Sp.map Z.g.ψ) ≫ (z i).hom = (t.hom ≫ Sp.map Z.g.ψ) ≫ (z j).hom at eq
  rw [← Sp.map_pre t.hom,← Sp.map_comp] at eq
  have : IsDominant (Sp.map ((Sp.pre t.hom).comp Z.g.ψ)) := Deligne.dominant_sp_map _ (Z.face_injective inj ker)
  have hij : i = j := by
    apply iz
    apply SFT.Hom.ext'
    exact ext_of_isDominant_of_isSeparated X.U.π ((z i).over.trans (z j).over.symm) _ eq
  rw [hij]

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.face_separate
