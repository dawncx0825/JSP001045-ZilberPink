import JSP1045.PrymNearScopes
import JSP1045.PrymNearOpenFace
import JSP1045.PrymNearOpenSelection

/-! Uniform motion on the relative open curve, without changing the smoothing. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.MarkedSmoothing.OpenFace
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover
open scoped unitInterval

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C}
    {o : Hom D Z.C.Y.H}
    {S : Scheme.{0}} {Y : SFT S} {L : Y.X.Line} {a : Y.X.Raw}
    {E : DoubleCover L (a^2)} {ha : L.Reg a} {f : C(D.Pt,S.pt ℂ)}
    (H : Z.OpenFace F o (Y := Y) E ha f)

theorem whole_motion [AnalyticMoves] [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)
    (zero : o.ψ Z.C.t = 0) (x : D.Pt) :
    ∃ V ∈ 𝓝 x, ∀ γ : C(I,D.Pt), (∀ i, γ i ∈ V) →
      ∃ (J : Ribbon Z.C.forget.pt (Near.time Z.C)) (W : Windows F.curve.π.pt F.flip.hom.pt J),
        (∀ i, J.j (i,0) = Z.C.Y.H.seat (o.pt (γ i))) ∧ W.Trims H.keep γ ∧
        ∃ T ∈ 𝓝 (0 : ℂ), Motion W.r W.b T := by
  have := F.separated
  let := Fintype.ofFinite Z.C.ι
  have hp := StiffGeometry.proper F.curve.π
  let l := Z.C.Y.H.seat.comp o.pt
  have z (x) : Near.time Z.C (l x) = 0 := scope_zero zero x
  have node (w) (e : F.curve.π.pt w = l x) (n : (x,w) ∉ H.keep) : F.nodalPoint w :=
    F.node_fixed (by rw [e,z]) (H.fix x w e n)
  have fin : {w | F.curve.π.pt w = l x ∧ (x,w) ∉ H.keep}.Finite := by
    apply ((F.finite_nodes (Z.bar_dim dim) (l x)).image Subtype.val).subset
    exact fun w h => ⟨⟨w,h.1⟩,node w h.1 h.2,rfl⟩
  obtain ⟨V,hv,g⟩ := trim_windows l x hp F.flip.hom.continuous_pt F.flip_inv
    H.omitted H.kept (axis_time Z.C (l x)) z (compact_axes (axis_chart Z.C _))
    fin H.fix (fun w e n => F.whole_chart (Z.bar_dim dim) (by rw [e,z]) (node w e n))
  refine ⟨V,hv,fun γ h => ?_⟩
  obtain ⟨J,W,k,u⟩ := g γ h
  obtain ⟨T,ht,_,mo⟩ := W.motion hp (F.whole_good (Z.bar_dim dim))
  exact ⟨J,W,k,u,T,ht,mo⟩

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.whole_motion
