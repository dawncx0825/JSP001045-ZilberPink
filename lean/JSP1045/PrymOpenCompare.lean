import JSP1045.PrymTowerReturn
import JSP1045.PrymOpenAlgebra

/-! Applying both monodromy bounds and the surviving marked vector
to the arithmetic comparison on the smaller parameter locus. -/
noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Function SFT Matrix Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Cell
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L
local notation "Loops" => Path.Homotopic.Quotient

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e) [Tangent.Current]
    {m n l : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype l] [DecidableEq l] (B : ArithmeticSystem 2 A.C.star.U.H m)
    {T : Hall} (g : Pass T A.S) {s : T.Mark} (b : A.atMark (g.lift s))

theorem compare_open {P : ArithmeticSystem 2 V n}
    (sc : Scalars L (sailAction P (A.p.lift A.s)))
    {a : A.atMark A.s} {i : Matrix m n ℚ} {R : Matrix m m ℚ}
    (h : Ray.Test B (P.pull A.p) A.s a i R)
    {Y W : SchFT V.A} {u : W ⟶ Y} [AlgebraicGeometry.Etale W.π] [IsProjective W.π]
    {k : Marking V n (Cell.pair u) 1} (fr : k.DefinesArithmeticTransport P)
    {k₀ : Type} [Fintype k₀] {γ : Matrix n k₀ ℚ} (graph : GraphColumns k (A.p.lift A.s) γ)
    {J : Hall} (p : Pass T J) (hp : p.Principal)
    {Y' W' : SchFT J.A} {u' : W' ⟶ Y'} [AlgebraicGeometry.Etale W'.π] [IsProjective W'.π]
    {k' : Marking J l (Cell.pair u') 1} {Q : ArithmeticSystem 2 J l}
    (fr' : k'.DefinesArithmeticTransport Q) (inj : Injective (T.eval s))
    (sc' : Scalars L (sailAction Q (p.lift s))) 
    (G : (m → L) → (l → L) → Prop)
    (geom : ∀ q : Loops (T.loc s) (T.loc s), ∀ v w, G v w →
      G ((Ray.action B g s b (T.sail q)).val *ᵥ v) (((Q.pull p).tr s s (T.sail q)).val *ᵥ w))
    (ζ : (l → ℚ) → Prop)
    (kernel : ∀ w, ζ w → forgetB _ _ _ u' ((k'.b (p.lift s)).equivFun.symm w) = 0)
    {D : Submodule L (m → L)} {β : Matrix l m L}
    (data : Near.OpenData G (A.residue B b)
      ((Ray.move B A.s (g.lift s) a b (Ray.track A.s (g.lift s))).val * i.map ρ * γ.map ρ) ζ D β) :
    ∃ C : Factor V, ∀ᶠ r in 𝓝 (1 : T.Route (T.loc s) (T.loc s)),
      SliceAction.compatible D β (Q.pull p)
        (Ray.action ((C.pull A.toBase).system B) g s b) r := by
  obtain ⟨x,w,hw,mem,nz,mark⟩ := data.witness
  refine A.compare_near B g b sc h fr graph p hp fr' inj sc' D β data.epi
    (fun q v hv => (data.read _ _).mp (geom q _ _ ((data.read _ _).mpr ⟨hv,rfl⟩)))
    data.sub _ rfl data.var data.ker _ (kernel w hw) x mem nz ?_
  rw [LinearEquiv.apply_symm_apply]
  exact mark

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.compare_open
