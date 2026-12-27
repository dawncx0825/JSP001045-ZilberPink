import JSP1045.PrymTowerGraph
import JSP1045.PrymRayAction
import JSP1045.PrymLocalSlice

/-! Applying the graph argument on the smaller family. All arithmetic
stability assertions follow from the compact invariant cycles and the
marked vector below, provided the Betti subquotient has the stated
position with respect to the residue. -/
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

lemma unchanged (C : Factor V) (q : Loops (T.loc s) (T.loc s)) :
    Ray.action ((C.pull A.toBase).system B) g s b (T.sail q) =
      Ray.action B g s b (T.sail q) := by
  have eq := A.coefficient_twist C b b (g.sendLift s s (T.sail q))
  rw [Pass.sendLift,Factor.send_val,Factor.sail] at eq
  apply Units.ext
  change (((C.pull A.toBase).system B).tr _ _
    (b.up b (g.sendLift s s (T.sail q)))).val = _
  rw [Factor.system_val,Pass.sendLift,eq,Units.val_one,map_one,one_smul]
  rfl

theorem compare_near {P : ArithmeticSystem 2 V n}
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
    (sc' : Scalars L (sailAction Q (p.lift s))) (D : Submodule L (m → L)) (β : Matrix l m L)
    (epi : ∀ w, ∃ v ∈ D, β *ᵥ v = w)
    (geom : ∀ q : Loops (T.loc s) (T.loc s),
      SliceAction.compatible D β (Q.pull p) (Ray.action B g s b) (T.sail q))
    (sub : (A.residue B b).mulVecLin.ker ≤ D)
    (Γ : Matrix m k₀ L)
    (hΓ : Γ = (Ray.move B A.s (g.lift s) a b
      (Ray.track A.s (g.lift s))).val * i.map ρ * γ.map ρ)
    (hvar : (A.residue B b).mulVecLin.range ≤ Γ.mulVecLin.range)
    (ker : ∀ v ∈ D, β *ᵥ v = 0 → v ∈ Γ.mulVecLin.range)
    (w : (Cell.pair u').HB (J.seat (J.loc (p.lift s))) ℚ 1) (hw : forgetB _ _ _ u' w = 0)
    (x : k₀ → L) (mem : Γ *ᵥ x ∈ D)
    (nz : β *ᵥ Γ *ᵥ x ≠ 0)
    (mark : β *ᵥ Γ *ᵥ x = ρ ∘ (k'.b (p.lift s)).equivFun w) :
    ∃ C : Factor V, ∀ᶠ r in 𝓝 (1 : T.Route (T.loc s) (T.loc s)),
      SliceAction.compatible D β (Q.pull p)
        (Ray.action ((C.pull A.toBase).system B) g s b) r := by
  obtain ⟨C,fix⟩ := A.fix_columns B sc h fr graph
  have nil : R.map ρ * R.map ρ = 0 := by
    rw [← Matrix.map_mul,h.nil,Matrix.map_zero _ (map_zero _)]
  have n0 := Ray.nil_at B g s b a h.inertia nil
  have eq : (B.tr _ _ b.inertia)⁻¹.val = 1 + A.residue B b := by
    unfold residue
    abel
  refine ⟨C,SliceAction.near D β (A.residue B b) Γ (Q.pull p) _ inj
    (Ray.continuous_action _ _ _ _) (principal_scalars Q hp sc') epi ?_ sub hvar ker
    (Ray.action_scale B g s b (C.pull A.toBase) eq n0)
    (by rw [hΓ]; exact fix g s b) ⟨x,mem,nz,?_⟩⟩
  · intro q
    unfold SliceAction.compatible
    rw [A.unchanged B g b C q]
    exact geom q
  · rw [mark]
    have ip : Injective (J.eval (p.lift s)) := by
      change Injective (J.loc (p.lift s))
      rw [p.loc_lift]
      exact inj.comp hp.injective
    have t := (p.toHom.continuous_send (p.loc_lift s).symm (p.loc_lift s).symm).tendsto
      (1 : T.Route (T.loc s) (T.loc s))
    have z : p.send (p.loc_lift s).symm (p.loc_lift s).symm
        (1 : T.Route (T.loc s) (T.loc s)) = 1 := by
      have b := p.toHom.send_dock (p.loc_lift s).symm (p.loc_lift s).symm rfl
      rw [T.dock_rfl,J.dock_rfl] at b
      exact b
    rw [z] at t
    filter_upwards [t.eventually (fix_graph fr' ip)] with r hr
    exact hr w hw

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.compare_near
