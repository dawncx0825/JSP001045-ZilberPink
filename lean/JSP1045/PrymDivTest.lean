import JSP1045.PrymNodeCatalogue
import JSP1045.PrymDivAxisRing
import JSP1045.PrymNodeFibers

noncomputable section
set_option maxHeartbeats 1700000
set_option quotPrecheck false
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT Function Set Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Central Near MarkedSmoothing HallTile Lattice.Chart
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable {K T V J : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (u : Pass J F.a.J) (p : Pass T J)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))

namespace Star
variable [Current] [StiffGeometry]

variable {E : F.Split} {D : F.CompleteSplit}
    {P : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    {D' : (A.smoothing he).CompactSplit}
    {Y : P.Face (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ}
    {j : Cart (Sp.map (u.comp p).ψ) Y.Z F.Z.bar}
    {o : Common j D F.m.transverse.sr Y.E ((A.smoothing he).m.transverse.sr.pull Y.b.hom)}
    (R : F.Landing D E (A.smoothing he) P (A.narrow g) (u.comp p) Y j o)
    (E₀ : (A.smoothing he).Split)
    (c : SFT.Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve P.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip P.flip)
    {r₀ : ℕ} {l : Type} [Fintype l] [DecidableEq l]
    {W : SNC J.A} {D₁ : SchFT J.A} {i : D₁ ⟶ W.U}
    {r : Cart (Sp.map u.ψ) W.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D₁ (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {Q : Panel 2 J l} {k : Marking J l (Cell.pair i) 1}

    {dQ : Module.Basis l J.A ((Cell.pair i).HN 1)}
    (fr : k.DefinesPeriodFrame dQ Q)
    {S : Hall} {α : Type} [Fintype α] {b : FreeBase (hallChart S) α}
    {R₁ : Coeff b.star.U.H (Fin r₀)} {model : Model b.toCurveInduction R₁}
    {L : LogChange b R₁ model} {o' : Hom L.J b.Y.H} (focus : L.Focus o')
    [Fintype b.ι] {S₀ : Hall} (j₁ : Pass S₀ T) (w : Pass S S₀)
    {X' : SchFT b.star.U.A} {σ : X' ⟶ X'}
    (M₁ : AntiMarking X' σ R₁.toArithmeticSystem)
    (d : Hom b.Y.H A.C.Y.H) (v : Pass b.star.U.H A.C.star.U.H)
    (a : Cart (Sp.map v.ψ) X' (A.smoothing he).cov.curve)
    (time : d.ψ A.C.t = b.t) (comm : A.C.star.loc.comp v.toHom = d.comp b.star.loc)
    (base : d.comp o' = (A.narrow g).comp ((j₁.comp w).comp L.u).toHom)

open Filter _root_.Topology Graph.Generic
variable {d₀ : Type} [Fintype d₀]
    (vv : d₀ → (Fin r₀) → Rx (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))
    (vv₀ : (Fin r₀) → Rx (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))
    (ww : d₀ → l → FractionRing S₀.A) (tall : Set d₀)



variable {P₀ : SNC (FractionRing S₀.A)}
    {W₁ W₂ : SchFT (Rx (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))}
    (c₀ : Cart (Sp.map ((algebraMap S₀.A (FractionRing S₀.A)).comp
      (((A.narrow g).comp j₁.toHom).ψ.comp (A.C.x.ψ.comp (A.smoothing he).u.ψ)))) P₀.bar
      (A.smoothing he).Z.bar)
    (j₂ : Cart (Sp.map (((incl (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ))).comp v.ψ).comp
        A.C.star.loc.ψ)) W₁ P.curve)
    (p₀ : W₁ ⟶ W₂)
    (a₁ : Cart (Sp.map (Graph.Generic.coeff (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))) W₂ P₀.bar)

include focus comm dim pc in
theorem catalogue_tests
    (pu : u.Pointed) (nt : Nontrivial (D₁.pt (J.seat J.a)))
    (coeffs : A.C.x.comp d =
      (A.C.x.comp ((A.narrow g).comp j₁.toHom)).comp (w.toHom.comp b.x))
    (sq : j₂.hom ≫ P.D.p ≫ P.q = (p₀.hom ≫ a₁.hom) ≫ c₀.hom)
    (data : R.Catalogue M₁ (a.comp c) ht k Q ((algebraMap S₀.A (FractionRing S₀.A)).comp (p.comp j₁).ψ) c₀ j₂ p₀ a₁
      ((((incl (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ))).comp v.ψ).comp A.C.star.loc.ψ) A.C.t) (fun l => (((incl (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ))).comp v.ψ).comp A.C.star.loc.ψ) (A.C.k l))
      j₁ (algebraMap S₀.A (FractionRing S₀.A)) vv vv₀ ww tall (incl (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))) :
    A.AxisTests he g u p R E₀ c ht (k := k) (o' := o') j₁ w M₁ d v a vv vv₀ ww tall Q := by
  trace "catalogue-0"
  intro s hs s₀ U card q motion origin y₁ φ β cal
  trace "catalogue-1"
  obtain ⟨pcf,nf,disc,fin,ne,fo,do'⟩ :=
    F.node_fibers dim pc D E (j := R.j) R.co u t pu nt (u.comp p) (T.loc s₀)
  trace "catalogue-2"
  have hσ := cal.marked focus.1
  let y₀ := (w.comp L.u).pt (L.J.loc s)
  have eq₀ : T.loc s₀ = j₁.pt y₀ := ((j₁.comp w).comp L.u).loc_lift s
  have hσ' : φ.comp (algebraMap S₀.A (FractionRing S₀.A)) = y₀.toRingHom := hσ
  trace "catalogue-3"
  have hw : (Sp.map ((algebraMap S₀.A (FractionRing S₀.A)).comp (p.comp j₁).ψ)).pt (Sp.pt φ) = J.seat (J.loc (p.lift s₀)) := by
    rw [p.loc_lift,eq₀,Sp.map_pt,Sp.toRingHom_pt,← RingHom.comp_assoc,hσ'] <;> rfl
  trace "catalogue-4"
  have rev := FaceFrame.reverse_apply p _ (Cell.Along.isCart_pairCart ht) (seat_comp u p) k s₀
  have coeffs' := congrArg (fun f : Hom b.Y.H A.S => Repoint.lastHom f A.generic) coeffs
  trace "catalogue-5"
  obtain ⟨diag,cf⟩ := axis_realized (B := b) (C := (A.smoothing he).C) (P := P₀) P ((A.narrow g).comp j₁.toHom) w d v comm coeffs' j₂ c₀ p₀ a₁ cal motion sq
  trace "catalogue-6"
  have heq : (fun x => Sp.pt (β x).toRingHom) = β := funext fun _ => Sp.pt_toRingHom _
  rw [← heq] at diag
  trace "catalogue-7"
  have atPoint := data y₀ φ hσ'
  trace "catalogue-8"
  rw [← eq₀] at atPoint
  trace "catalogue-9"
  have xx := atPoint (p.lift s₀) (FaceFrame.reverseAt p (seat_comp u p) s₀) hw
    (openCoord u p E ht k s₀) rev card U motion origin (fun t => (β t).toRingHom) y₁
    cal.restrict diag cf
  trace "catalogue-10"
  exact ⟨xx.onto,xx.flags,xx.upper,xx.windows⟩

end Star
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Star.catalogue_tests

