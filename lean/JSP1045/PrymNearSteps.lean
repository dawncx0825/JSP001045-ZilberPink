import JSP1045.PrymNearScope

/-! Local synchronization for independent cuts and views.
A change of cut at a single point is treated as a constant path. -/
noncomputable section
set_option maxHeartbeats 390000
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
    (o : Hom D Z.C.Y.H) (f : C(D.Pt,(Sp Z.B.A).pt ℂ))

variable {Z F E o f}
    {u v : D.Pt} {zero : o.ψ Z.C.t = 0}
    (A : Z.Scope F E o f u) (B : Z.Scope F E o f v)

def Scope.Step (p : Path u v) : Prop :=
  ∃ J : Ribbon Z.C.forget.pt (Near.time Z.C),
    Normal J (o.pt ∘ p) ∧ A.axis = Z.onAxis J 0 ∧ B.axis = Z.onAxis J 1 ∧
      ∃ W : Windows F.curve.π.pt F.flip.hom.pt J, W.Deletes (Z.retained F) ∧
        ∃ T ∈ 𝓝 (0:ℂ), Motion W.r W.b T

variable [Current] [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f x)

include base in
theorem Scope.Step.read {p : Path u v} (h : A.Step B p) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.Test ε) (R : B.Test ε)
      (a : AtRay Z.C o zero u) (b : AtRay Z.C o zero v)
      (ha : A.RunsAt ε a) (hb : B.RunsAt ε b),
      ∃ q : Path (Z.finish a) (Z.finish b),
        a.up b (D.sail (.mk p)) = Z.C.star.U.H.sail (.mk q) ∧
        ∀ (y : P.betti (Z.finish a)) (x : Z.relAt E (f u)),
          A.Reads c L ha y x → B.Reads c R hb (carry P q y)
            ((Z.split_stable E dim f).rel.tr ℚ 1 (.mk p) x) := by
  obtain ⟨J,normal,hA,hB,W,del,T,ht,mot⟩ := h
  have eq (i) : Z.pointBase (J.j (i,0)) = f (p i) :=
    (congrArg Z.pointBase (normal i)).trans (base _)
  rcases A with ⟨a,ca,U,g,dg,hg,V,hv,gain⟩
  rcases B with ⟨b,cb,M,k,dk,hk,S,hs,win⟩
  change a = _ at hA
  change b = _ at hB
  subst a b
  exact Z.radial_transport F E (P := P) (zero := zero) c W f p dim normal del eq mot ht
    g k hg hk U M hv hs

theorem Scope.Step.available {p : Path u v} (h : A.Step B p) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ (a : AtRay Z.C o zero u) (b : AtRay Z.C o zero v),
      A.RunsAt ε a ∧ B.RunsAt ε b := by
  obtain ⟨J,normal,hA,hB,_⟩ := h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds J.pos)]
    with ε ep es
  obtain ⟨a,ha⟩ := normal.at_ray zero ep es 0 p.source
  obtain ⟨b,hb⟩ := normal.at_ray zero ep es 1 p.target
  exact ⟨a,b,(A.runs_iff hA).mpr ha,(B.runs_iff hB).mpr hb⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.Scope.Step.read
