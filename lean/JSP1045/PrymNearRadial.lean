import JSP1045.PrymNearSynchronized
import JSP1045.PrymNearRide

/-! At a sufficiently small positive radius, the comparison of the
cut fibers is compatible with the actual lift of a path on the edge. -/
noncomputable section
set_option maxHeartbeats 460000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover
open scoped unitInterval

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    (E : Z.Split) {P : InteriorCover Z.W Z.u Z.C}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) P.curve F.curve)
    {o : Hom D Z.C.Y.H} {zero : o.ψ Z.C.t = 0}
    {J : Ribbon Z.C.forget.pt (Near.time Z.C)}
    (W : Windows F.curve.π.pt F.flip.hom.pt J)
    {u v : D.Pt} (f : C(D.Pt,(Sp Z.B.A).pt ℂ)) (γ : Path u v)

abbrev finish {x : D.Pt} (a : AtRay Z.C o zero x) := Z.C.star.U.H.loc (a.lift 1)

lemma radial_time {x : D.Pt} {a : AtRay Z.C o zero x} {ε : ℝ} {i : I}
    (h : RadialAt J ε i a.ray) : AtTime J ε i (Z.finish a) := by
  have e : rayTime ε 1 = ε := by simp [rayTime]
  have q := (h.1 1).symm.trans a.runs.finish
  rw [e] at q
  unfold AtTime
  rw [← Sp.pt_toRingHom (J.j (i,ε)),q]
  exact Z.C.star.loc.seat _

/-- A path on the central face, synchronized with any two choices of radial marks. -/
theorem radial_transport [Current] [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)
    (normal : Normal J (o.pt ∘ γ))
    (del : W.Deletes (Z.retained F)) (eq : ∀ i, Z.pointBase (J.j (i,0)) = f (γ i))
    {T : Set ℂ} (mot : Motion W.r W.b T) (ht : T ∈ 𝓝 (0 : ℂ))
    (g : Z.centralView F E J 0 (f u)) (k : Z.centralView F E J 1 (f v))
    (hg : ∀ w, Z.Reflects F E (F.above (slice J 0) (g w).val) w.val)
    (hk : ∀ w, Z.Reflects F E (F.above (slice J 1) (k w).val) w.val)
    (A : Z.endCut F 0 J) (B : Z.endCut F 1 J)
    {V U : Set ℂ} (hv : V ∈ 𝓝 (0 : ℂ)) (hu : U ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.Comparison V ε) (R : B.Comparison U ε)
      (a : AtRay Z.C o zero u) (b : AtRay Z.C o zero v)
      (ha : RadialAt J ε 0 a.ray) (hb : RadialAt J ε 1 b.ray),
      ∃ q : Path (Z.finish a) (Z.finish b),
        a.up b (D.sail (.mk γ)) = Z.C.star.U.H.sail (.mk q) ∧
        ∀ (y : P.betti (Z.finish a)) (x : Z.relAt E (f u)),
          Z.Sees F E c g L (Z.radial_time ha) y x →
          Z.Sees F E c k R (Z.radial_time hb) (carry P q y)
            ((Z.split_stable E dim f).rel.tr ℚ 1 (.mk γ) x) := by
  have move := Z.synchronized F E (P := P) c W f γ dim del eq mot ht g k hg hk A B hv hu
  filter_upwards [move,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds J.pos)] with ε m ep es
  intro L R a b ha hb
  obtain ⟨q,hq,up⟩ := normal.ride zero ep es a b ha hb
  exact ⟨q,up,m L R q hq _ _⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.radial_transport
