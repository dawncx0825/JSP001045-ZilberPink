import JSP1045.PrymDivInterior
import JSP1045.PrymDivPaired
import JSP1045.PrymDivUsable
import JSP1045.PrymVanBranch

/-! Every pair of loops of the Legendre and branch systems can
simultaneously be transported by a loop in the star, with the original
base fixed throughout. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.InteriorCover
open AlgebraicGeometry CategoryTheory Scheme Set Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems MumfordTate.M
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.CurveDetection

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u C) {Y : SchFT ℂ} {σ : K.A →+* ℂ}
    (b : SFT.Cart (Sp.map σ) Y X) (D : W.system)
    {B : Type} [TopologicalSpace B] [T2Space B] (e : (W.ι → ℂ) ≃ₜ B)
    {x : C.star.U.Pt} (hx : x.toRingHom.comp P.baseRing = σ)

abbrev params (_P : InteriorCover W u C) := C.coeff (u.ψ ∘ W.c) (u.ψ ∘ W.a)

lemma proj_params (x : C.star.U.Pt) :
    P.proj.pt (C.star.U.H.seat x) =
      AffineSpace.pt (Sp.pt (x.toRingHom.comp P.baseRing)) (P.params x) := by
  rw [P.proj_pt,Sp.map_pt]
  change AffineSpace.pt (Sp.pt (x.pt.toRingHom.comp P.baseRing)) (x.pt.toRingHom ∘ P.branch) = _
  rw [Sol.toRingHom_pt]
  rfl

variable [Smooth X.π] [IsProper X.π] [IsLocallyNoetherian X.X]

omit [IsProper X.π] [IsLocallyNoetherian X.X] in
include hx in
lemma params_good : P.params x ∈ (W.pull b.pb).good :=
  W.good_of_smooth b P.pb P.branch P.D P.smooth x.toRingHom hx

def bank : (W.pull b.pb).good ≃ₜ (W.packet b D e).good :=
  e.subtype (fun z => by
    change z ∈ (W.pull b.pb).good ↔ e.symm (e z) ∈ (W.pull b.pb).good
    rw [e.symm_apply_apply])

def atParam (hx : x.toRingHom.comp P.baseRing = σ) : (W.packet b D e).good :=
  bank b D e ⟨P.params x,P.params_good b hx⟩

lemma atParam_val : (P.atParam b D e hx).val = e (P.params x) := rfl

theorem synchronize (l : Pass C.star.U.H (LegendreFamily.line J.E).H)
    (hl : l.ψ ((LegendreFamily.line J.E).X ()) = C.time)
    (p : Path (l.pt x) (l.pt x)) (a : Path (P.atParam b D e hx) (P.atParam b D e hx)) :
    ∃ (q : Path x x) (r : Path (P.atParam b D e hx) (P.atParam b D e hx)),
      FixedBase C.origin q ∧ (q.map l.pt.continuous).Homotopic p ∧
      r.Homotopic a ∧ ∀ t, P.proj.pt (C.star.U.H.seat (q t)) =
        AffineSpace.pt (Sp.pt σ) (e.symm (r t).val) := by
  let G := LegendreFamily.line J.E
  have inj : Function.Injective (fun z : G.H.Pt => z (G.X ())) := by
    intro y z h
    exact G.injective_coord (funext fun i => by cases i; exact h)
  have : Smooth Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  have : IsProper Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  let d := bank b D e
  let y := (⟨P.params x,P.params_good b hx⟩ : (W.pull b.pb).good)
  let a' : Path y y :=
    (a.map d.symm.continuous).cast (d.symm_apply_apply _).symm (d.symm_apply_apply _).symm
  obtain ⟨q,r,f,m,k,z⟩ := C.paired_loops (u.ψ ∘ W.c) (u.ψ ∘ W.a) l _ inj hl
    (W.pull b.pb).zo_good (P.params_good b hx) p a'
  have ha : a'.map d.continuous = a :=
    Path.ext (funext fun t => d.apply_symm_apply _)
  refine ⟨q,r.map d.continuous,f,m,?_,?_⟩
  · exact ha ▸ k.map (⟨d,d.continuous⟩ : C(_, _))
  intro t
  have ht : (q t).toRingHom.comp P.baseRing = σ :=
    Eq.trans (congrArg (fun y : J.Pt => (u.pt y).toRingHom) (f t)) hx
  rw [P.proj_params,ht]
  change AffineSpace.pt _ (P.params (q t)) = AffineSpace.pt _ (e.symm (e (r t).val))
  rw [e.symm_apply_apply,show P.params (q t) = _ from z t]

end JSP1045.Prym.InteriorCover
#print axioms JSP1045.Prym.InteriorCover.synchronize
