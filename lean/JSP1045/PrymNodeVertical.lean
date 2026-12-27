import JSP1045.PrymNodeSweep

/-! Vertical monodromy on the affine plane over the original anchor.
The same construction works on a pointed principal open of the plane. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Set SFT
open OAI.NumberTheory.Transcendence Betti Analytic
open PeriodBounds.MarkedSystems

variable {K V : Hall} {p : Pass V (planeHall K)} {g : Pass V K}
    {X : SNC K.A} {U D : SchFT V.A}
    {s c d : X.bar.X.Raw}

lemma restrict_sep (h : FiberSep X.bar (K.seat K.a) s c d (range X.j.hom)ᶜ) :
    FiberSep X.U (K.seat K.a) (X.j.hom.rawMap s) (X.j.hom.rawMap c)
      (X.j.hom.rawMap d) ∅ := by
  have val (y : X.U.pt (K.seat K.a)) : (X.j.pt y).val = X.j.hom.pt y.val := rfl
  have mem (y) (hy : y ∈ fiberZeros X.U (K.seat K.a) (X.j.hom.rawMap s) ∅) :
      X.j.pt y ∈ fiberZeros X.bar (K.seat K.a) s (range X.j.hom)ᶜ :=
    ⟨fun e => e ⟨y.val.support,rfl⟩, mt (X.j.hom.isUnit_rawMap _ _).mpr hy.2⟩
  constructor
  · intro y hy
    rw [← Scheme.pt.eval_pt,← val]
    exact h.den _ (mem y hy)
  · intro y hy z hz ne
    simp only [← Scheme.pt.eval_pt,← val]
    exact h.sep _ (mem y hy) _ (mem z hz) ((SFT.Hom.injective_pt _).ne ne)

lemma Parameters.fixed_base (t : Parameters p)
    (e : g.toHom = (forgetAxes K).comp p.toHom) (z) :
    (Sp.map g.ψ).pt (V.seat (t.param z)) = K.seat K.a := by
  apply g.toHom.seatOfEq
  rw [e,Hom.comp_pt,ContinuousMap.comp_apply,t.value]
  exact Sol.ext fun x => MvPolynomial.eval₂Hom_C _ _ _

lemma Parameters.coordinate (t : Parameters p) (z) (i : Bool) :
    (t.param z) (p.ψ (MvPolynomial.X i)) = coords z.val i := by
  have eq := DFunLike.congr_fun (t.value z) (MvPolynomial.X i)
  exact eq.trans (MvPolynomial.eval₂Hom_X' _ _ _)

variable {L : X.bar.X.Line}
    (r : Cart (Sp.map g.ψ) U X.U) (u : D ⟶ U) [IsPreimmersion u.hom]

def restriction {R : Scheme.{0}} {Y : SFT R} {f : Sp V.A ⟶ R} (r : Cart f U Y)
    (p : Pass V (planeHall K)) (s c d : Y.X.Raw) : U.X.Raw :=
  r.hom.rawMap s + r.hom.rawMap c * U.π.spCoord (p.ψ (MvPolynomial.X false)) +
    r.hom.rawMap d * U.π.spCoord (p.ψ (MvPolynomial.X true))

theorem vertical (hs : L.Reg s) (hc : L.Reg c) (hd : L.Reg d)
    (sep : FiberSep X.bar (K.seat K.a) s c d (range X.j.hom)ᶜ)
    (op : p.Principal) (ep : p.Pointed)
    (e : g.toHom = (forgetAxes K).comp p.toHom)
    (he : ExactZeros u (restriction r p (X.j.hom.rawMap s)
      (X.j.hom.rawMap c) (X.j.hom.rawMap d)))
    [PathConnectedSpace (X.U.pt (K.seat K.a))]
    [Nontrivial (D.pt (V.seat V.a))] :
    Sweeps r u V.seat V.a := by
  obtain ⟨t⟩ := parameters p op ep
  have base : (Sp.map g.ψ).pt (V.seat V.a) = K.seat K.a := by
    simpa only [t.center] using t.fixed_base e ⟨0,t.base⟩
  have : PathConnectedSpace (X.U.pt ((Sp.map g.ψ).pt (V.seat V.a))) := by
    rw [base];infer_instance
  have : CManifold (X.U.pt ((Sp.map g.ψ).pt (V.seat V.a))) :=
    inferInstanceAs (CManifold (X.U.π.An _))
  refine polynomial_sweeps r u t (hs.pull X.j.hom) (hc.pull X.j.hom) (hd.pull X.j.hom)
    (by rw [base];exact restrict_sep (X := X) sep) (fun z => (t.fixed_base e z).trans base.symm) ?_
  intro z y
  rw [he.on_fiber y,restriction,map_add,map_add,map_mul,map_mul,Scheme.Hom.eval_spCoord,
    Scheme.Hom.eval_spCoord,y.property]
  change _ + _ * (Sp.pt (t.param z).toRingHom).toRingHom _ +
    _ * (Sp.pt (t.param z).toRingHom).toRingHom _ = _ ↔ _
  rw [Sp.toRingHom_pt]
  simp only [Sol.coe_toRingHom,t.coordinate,coords,Scheme.pt.eval_pt]

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.vertical
