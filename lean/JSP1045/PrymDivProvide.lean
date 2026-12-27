import JSP1045.PrymDivCatalogueCore
import JSP1045.PrymDivFlagRule
import JSP1045.PrymDivTest
import JSP1045.PrymNodeFiberDim

noncomputable section
set_option maxHeartbeats 1800000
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




open Graph Geo
variable [Geo.Mixed] [Geo.Extraction] [LogFam.EvalFacts] [LogSch.DivisorFacts]
  [Nontrivial I] [IsAffineHom X.U.π] [IsProjective X'.π]

def Provided (model : Model b.toCurveInduction R₁) : Prop :=
  ∃ (M₁ : AntiMarking X' σ R₁.toArithmeticSystem)
    (idx : Type) (_ : Fintype idx) (vv : idx → Fin r₀ → Rx (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ))) (vv₀ : Fin r₀ → Rx (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))
    (ww : idx → l → FractionRing S₀.A) (tall : Set idx),
    ∀ (L : LogChange b R₁ model) (o' : Hom L.J b.Y.H), L.Focus o' →
      A.AxisTests he g u p R E₀ c ht (k := k) (o' := o') j₁ w M₁ d v a vv vv₀ ww tall Q

include fr dim pc comm hc in
theorem supply_columns (upper : FlagRule)
    (pu : u.Pointed) (pp : p.Pointed) (pj : j₁.Pointed)
    (hz : ∀ i, (u.comp (p.comp j₁)).ψ (F.a.coord i) = 0)
    (inj : Injective K.a.toRingHom) (iz : Injective z)
    (nt : Nontrivial (D₁.pt (J.seat J.a)))
    (init : Injective S₀.a.toRingHom)
    (proj : ((A.smoothing he)).cov.D.p ≫ ((A.smoothing he)).cov.q = c.hom ≫ P.D.p ≫ P.q)
    (root : c.hom.rawMap P.D.y = ((A.smoothing he)).cov.D.y)
    (aligned : j.hom = Y.b.hom ≫ (G.liftBar e).hom ≫ G.b.bar.hom)
    (line : j.hom.lineMap F.m.L = Y.b.hom.lineMap ((A.smoothing he)).m.L)
    (sectionEq : j.hom.rawMap F.m.s = Y.b.hom.rawMap ((A.smoothing he)).m.s)
    (coeffs : A.C.x.comp d =
      (A.C.x.comp ((A.narrow g).comp j₁.toHom)).comp (w.toHom.comp b.x))
    (flip : a.Comm a σ ((A.smoothing he)).cov.flip)
    (supply : ∀ {W' : SchFT (Rx (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))} (b' : Cart (Sp.map (incl (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))) W' X'),
      ∃ M' : AntiMarking X' σ R₁.toArithmeticSystem,
        FlagsAnti R₁ M' ∧ MeasuresAnti b' R₁ M')
    (R₂ : Model b.toCurveInduction R₁) :
    A.Provided he g u p R E₀ c ht (k := k) (Q := Q) (σ := σ)
      j₁ w d v a R₂ := by
  let K₀ := FractionRing S₀.A
  let ψ := (algebraMap S₀.A (FractionRing S₀.A))
  let ϕ := ψ.comp (p.comp j₁).ψ
  let v₀ := (u.comp p).comp j₁
  let P₀ := F.Z.baseChange (Sp.map (ψ.comp v₀.ψ))
  let a₂ : SnPair.Cart (Sp.map (ψ.comp v₀.ψ)) P₀ F.Z := F.Z.cart _
  let ρ₀ : K₀ →+* ℂ := IsFractionRing.lift init
  have : CharZero (FractionRing S₀.A) := by
    constructor
    intro m n hm
    have hmn := congrArg ρ₀ hm
    rw [map_natCast, map_natCast] at hmn
    exact Nat.cast_injective (R := ℂ) hmn
  have ext : ρ₀.comp ψ = S₀.a.toRingHom :=
    RingHom.ext (IsFractionRing.lift_algebraMap (K := K₀) init)
  have pc₀ : v₀.Pointed := (pu.comp pp).comp pj
  have := R.immersion
  obtain ⟨af,dm,cp,D₂,j₂,b₁,b₂,bb,sq,et,pj₂,closed,ad⟩ :=
    F.mark_chart u E ht (φ := ϕ) (P := P₀) dim a₂.U
  obtain ⟨A₀⟩ := F.anchors v₀ a₂ D E pc₀ hz inj iz ρ₀ ext dm R.co
    (Fintype.card (Fin r₀) + 1)
  obtain ⟨b₀,c₀,eq,hh,_,hs⟩ := factor_cart (g := ψ.comp j₁.ψ) j Y.b a₂.bar line sectionEq
  let a₁ := P₀.bar.cart (Sp.map (Graph.Generic.coeff (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ))))
  have coeffs' := congrArg (fun f : Hom b.Y.H A.S => Repoint.lastHom f A.generic) coeffs
  have eq₀ := ring_old (B := b) (C := (A.smoothing he).C) (A.smoothing he).u ((A.narrow g).comp j₁.toHom) w d v comm coeffs'
  obtain ⟨W₁,p₀,j₀,d₂,sm,pj₃,along,project,hroot⟩ :=
    axis_family P c root proj.symm a (i := incl (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ))) (Y := P₀) c₀ a₁ eq₀
  obtain ⟨M₁,flags,measure⟩ := supply j₀
  have dim' := A.compact_pencil_dim (F := F) (G := G) he dim
  have : Smooth ((A.smoothing he)).Z.bar.π := ((A.smoothing he)).Z.snc.smooth
  have : Smooth (P₀.bar.baseChange (Sp.map (Graph.Generic.coeff (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ))))).π :=
    MorphismProperty.of_isPullback a₁.pb P₀.snc.smooth
  have := IsRegularRing.of_smooth b.star.U.H.E b.star.U.H.A
  have ac : (a.comp c).Comm (a.comp c) σ P.flip := flip.trans hc
  obtain ⟨idx,fi,vv,vv₀,ww,tall,data⟩ :=
    R.catalogue_core M₁ (a.comp c) ht k Q ϕ c₀ d₂ p₀ a₁ ((((incl (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ))).comp v.ψ).comp A.C.star.loc.ψ) A.C.t)
      (fun l => (((incl (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ))).comp v.ψ).comp A.C.star.loc.ψ) (A.C.k l)) j₁ ψ (incl (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ))) bb
      ((G.liftBar e).hom ≫ G.b.bar.hom) aligned sectionEq j₀ hh a₂ eq A₀ pc dm dim'
      hs sq ρ₀ hroot along ac (fun {_ _} hm => upper hm flags) measure cp fr
  refine ⟨M₁,idx,fi,vv,vv₀,ww,tall,?_⟩
  intro L o' focus
  exact A.catalogue_tests he g u p dim pc R E₀ c ht focus j₁ w M₁ d v a comm
    vv vv₀ ww tall c₀ d₂ p₀ a₁ pu nt coeffs project data

end Star
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Star.supply_columns

