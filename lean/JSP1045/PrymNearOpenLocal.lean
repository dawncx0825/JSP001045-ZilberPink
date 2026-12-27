import JSP1045.PrymNearOpenProbe
import JSP1045.PrymNearOpenMotion
import JSP1045.PrymNearShared
import JSP1045.PrymNearScopes

/-! Restriction of the trace map to each endpoint of the open moving cut. -/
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
    {u v : D.Pt} (γ : Path u v) {J : Ribbon Z.C.forget.pt (Near.time Z.C)}
    (W : Windows F.curve.π.pt F.flip.hom.pt J)
    (norm : Normal J (o.pt ∘ γ)) (del : W.Trims H.keep γ)

def tracePoint (x : fiber W.r 0) : H.OpenTrace :=
  ⟨(γ (W.b x.val),W.loc x.val),by
    exact (Ribbon.section_eq _ _ _ x.val).trans ((congrArg (fun w => J.j (W.b x.val,w))
      (show W.r x.val = 0 from x.prop)).trans (norm _)),del.open_part x x.prop⟩

def trace : C(fiber W.r 0,traceSpace (total (X := Y) E ha) f γ) where
  toFun x :=
    let w := H.tracePoint γ W norm del x
    ⟨((H.home w).val.2,W.b x.val),(H.home w).prop.trans (congrArg f (H.over w))⟩
  continuous_toFun := by
    have m : Continuous (H.tracePoint γ W norm del) :=
      ((γ.continuous.comp (W.b.continuous.comp continuous_subtype_val)).prodMk
        (W.loc.continuous.comp continuous_subtype_val)).subtype_mk _
    exact (((H.home.continuous.comp m).subtype_val.snd).prodMk
      (W.b.continuous.comp continuous_subtype_val)).subtype_mk _

structure AtCut (i : I) (x : D.Pt) where
  P : H.cutAt x (Z.onAxis J i)
  l : C(P.A,W.Z)
  edge : AtEnd P.clock W.r W.b i l
  loc : ∀ z, W.loc (l z) = F.above (slice J i) z.val
  base : ∀ z, W.b (l z) = i

include norm del in
theorem atCut (dim : ∀ x, X.U.π.rdim x = 1) (i : I) (x : D.Pt) (e : γ i = x) :
    Nonempty (H.AtCut W i x) := by
  subst x
  let a := slice J i
  have fix (v : F.disk a) (h : v ∈ F.singular a) :
      F.proj a v = 0 ∧ F.flip.hom.pt (F.above a v) = F.above a v := by
    have he := (F.endpoint J i).time_eq v (by rw [show F.proj a v = 0 from h.1,norm_zero];exact J.pos)
    exact ⟨h.1,F.fixed_node (he.trans h.1) h.2⟩
  have sub := H.deleted_sub (A := Z.onAxis J i) (x := γ i) (norm i)
  obtain ⟨P,eq⟩ := (F.endpoint J i).corners_at (O := {z | (γ i,z) ∈ H.keep})
    (W := W) (del i) (fun _ => Iff.rfl)
    (F.singular_finite a (Z.bar_dim dim)) sub fix
  obtain ⟨l,r,m,g⟩ := (F.endpoint J i).at_end P eq
  exact ⟨P,l,r,m,g⟩

theorem trace_end (i : I) (x : D.Pt) (e : γ i = x)
    (center : (Z.onAxis J i).y.val = Z.C.Y.H.seat (o.pt x)) (U : H.AtCut W i x) :
    (H.trace γ W norm del).comp (onLevel (U := {0}) U.l U.edge.over) =
      (enter (total (X := Y) E ha) f γ i e).comp ((fromView (H.view center)).comp U.P.toPunct) := by
  apply ContinuousMap.ext
  intro z
  let t := onLevel (U := {0}) U.l U.edge.over z
  have eq : H.tracePoint γ W norm del t = H.seen center (U.P.toPunct z) := by
    apply Subtype.ext
    exact Prod.ext ((congrArg γ (U.base z.val)).trans e) (U.loc z.val)
  refine Subtype.ext (Prod.ext ?_ (U.base z.val))
  exact congrArg (fun w => (H.home w).val.2) eq

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.trace_end
end

/-! Motion of the specialization graph along an open subfamily. -/
noncomputable section
set_option maxHeartbeats 510000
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
    {u v : D.Pt} (γ : Path u v) {J : Ribbon Z.C.forget.pt (Near.time Z.C)}
    (W : Windows F.curve.π.pt F.flip.hom.pt J)
    (norm : Normal J (o.pt ∘ γ)) (del : W.Trims H.keep γ)


variable {P : InteriorCover Z.W Z.u Z.C}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) P.curve F.curve)
    {zero : o.ψ Z.C.t = 0} [Current] [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)

include norm del dim in
theorem radial (cu : (Z.onAxis J 0).y.val = Z.C.Y.H.seat (o.pt u))
    (cv : (Z.onAxis J 1).y.val = Z.C.Y.H.seat (o.pt v))
    {T : Set ℂ} (mot : Motion W.r W.b T) (ht : T ∈ 𝓝 (0 : ℂ))
    (U : H.cutAt u (Z.onAxis J 0)) (V : H.cutAt v (Z.onAxis J 1))
    {I₀ I₁ : Set ℂ} (hv : I₀ ∈ 𝓝 (0 : ℂ)) (hu : I₁ ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : U.Comparison I₀ ε) (R : V.Comparison I₁ ε)
      (a : AtRay Z.C o zero u) (b : AtRay Z.C o zero v)
      (ha₀ : RadialAt J ε 0 a.ray) (hb : RadialAt J ε 1 b.ray),
      ∃ q : Path (Z.finish a) (Z.finish b),
        a.up b (D.sail (.mk γ)) = Z.C.star.U.H.sail (.mk q) ∧
        ∀ (y : P.betti (Z.finish a)) (x : (pair (glue (X := Y) E ha)).HB (f u) ℚ 1),
          L.Rel (F.starAt (P := P) c (Z.radial_time ha₀) y) (moved E ha (f u) (H.view cu) x) →
          R.Rel (F.starAt (P := P) c (Z.radial_time hb) (carry P q y))
            (moved E ha (f v) (H.view cv) (H.stable.rel.tr ℚ 1 (.mk γ) x)) := by
  have := F.separated
  let A := Classical.choice (H.atCut γ W norm del dim 0 u γ.source)
  let B := Classical.choice (H.atCut γ W norm del dim 1 v γ.target)
  have ea := H.trace_end γ W norm del 0 u γ.source cu A
  have eb := H.trace_end γ W norm del 1 v γ.target cv B
  have d := Z.bar_dim dim
  have m := H.stable.motion (P := A.P) (Q := B.P) (a := A.l) (b := B.l) γ
    (H.view cu) (H.view cv) A.edge B.edge.over (H.trace γ W norm del) ea eb
    (F.nodal _ d) (F.nodal _ d)
    (Z.invol_section F _) (F.exchange_proj _) (F.exchange_chart _ d)
    (Z.invol_section F _) (F.exchange_proj _) (F.exchange_chart _ d)
    mot ht U V hv hu
  filter_upwards [m,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds J.pos)]
    with ε tr ep es
  intro L R a b ha₀ hb
  obtain ⟨q,hq,up⟩ := norm.ride zero ep es a b ha₀ hb
  refine ⟨q,up,fun y x e => ?_⟩
  have near := F.smooth_across (P := P) c W q hq (Z.radial_time ha₀) (Z.radial_time hb) A.P B.P
    A.edge.over B.edge.over A.base B.base A.loc B.loc y
  exact tr L R _ _ x near e

variable {H} {E₀ : Z.Split} {f₀ : C(D.Pt,(Sp Z.B.A).pt ℂ)}
    (A : H.Probe E₀ f₀ u) (B : H.Probe E₀ f₀ v)

def Probe.Step (p : Path u v) : Prop :=
  ∃ J : Ribbon Z.C.forget.pt (Near.time Z.C),
    Normal J (o.pt ∘ p) ∧ A.full.axis = Z.onAxis J 0 ∧ B.full.axis = Z.onAxis J 1 ∧
      ∃ W : Windows F.curve.π.pt F.flip.hom.pt J, W.Trims H.keep p ∧
        ∃ T ∈ 𝓝 (0:ℂ), Motion W.r W.b T

include dim in
theorem Probe.Step.read {p : Path u v} (h : A.Step B p) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.Test ε) (R : B.Test ε)
      (a : AtRay Z.C o zero u) (b : AtRay Z.C o zero v)
      (ha₀ : A.RunsAt ε a) (hb : B.RunsAt ε b),
      ∃ q : Path (Z.finish a) (Z.finish b),
        a.up b (D.sail (.mk p)) = Z.C.star.U.H.sail (.mk q) ∧
        ∀ (y : P.betti (Z.finish a)) (x : (pair (glue (X := Y) E ha)).HB (f u) ℚ 1),
          A.Reads c L ha₀ y x → B.Reads c R hb (carry P q y)
            (H.stable.rel.tr ℚ 1 (.mk p) x) := by
  obtain ⟨J,normal,hA,hB,W,t,T,ht,mot⟩ := h
  rcases A with ⟨⟨a,ca,_⟩,U,V,hv,_⟩
  rcases B with ⟨⟨b,cb,_⟩,M,R,hr,_⟩
  change a = _ at hA
  change b = _ at hB
  subst a b
  exact H.radial (P := P) (zero := zero) p W normal t c dim ca cb mot ht U M hv hr

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.Step.read
end

/-! Both cuts and radial markings may be chosen locally and glued at shared endpoints. -/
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
    {E₀ : Z.Split} {f₀ : C(D.Pt,(Sp Z.B.A).pt ℂ)}
    [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f₀ x)

include dim base in
theorem local_steps (E₀ : Z.Split) (zero : o.ψ Z.C.t = 0) (x : D.Pt) :
    ∃ V ∈ 𝓝 x, ∀ u v (p : Path u v), range p ⊆ V →
      ∃ (A : H.Probe E₀ f₀ u) (B : H.Probe E₀ f₀ v), A.Step B p := by
  obtain ⟨V,hV,t⟩ := H.whole_motion dim zero x
  refine ⟨V,hV,fun u v p hp => ?_⟩
  obtain ⟨J,W,n,d,T,ht,m⟩ := t p.toContinuousMap (fun i => hp (mem_range_self i))
  obtain ⟨A,hA⟩ := H.at_axis dim base E₀ (Z.onAxis J 0)
    ((n 0).trans (congrArg (Z.C.Y.H.seat ∘ o.pt) p.source))
  obtain ⟨B,hB⟩ := H.at_axis dim base E₀ (Z.onAxis J 1)
    ((n 1).trans (congrArg (Z.C.Y.H.seat ∘ o.pt) p.target))
  exact ⟨A,B,J,n,hA,hB,W,d,T,ht,m⟩

variable {H} {x y : D.Pt}

include dim in
theorem Probe.constant (zero : o.ψ Z.C.t = 0) (A B : H.Probe E₀ f₀ x) :
    A.Step B (Path.refl x) := by
  have := F.separated
  obtain ⟨V,hV,t⟩ := H.whole_motion dim zero x
  obtain ⟨J,W,n,d,_⟩ := t (ContinuousMap.const I x) (fun _ => mem_of_mem_nhds hV)
  obtain ⟨R,e,l,r⟩ := TimeAxis.join (A.full.center.trans B.full.center.symm)
  have norm (i) := (e i).trans A.full.center
  obtain ⟨U,g⟩ := d.change (R := R) (fun i => (n i).trans (norm i).symm)
  obtain ⟨T,ht,_,mot⟩ := U.motion (StiffGeometry.proper F.curve.π)
    (F.whole_good (Z.bar_dim dim))
  exact ⟨R,norm,l,r,U,g,T,ht,mot⟩

variable [Current] {zero : o.ψ Z.C.t = 0}
    (A : H.Probe E₀ f₀ x) (B : H.Probe E₀ f₀ y)

theorem Probe.Step.available {p : Path x y} (h : A.Step B p) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ (a : AtRay Z.C o zero x) (b : AtRay Z.C o zero y),
      A.RunsAt ε a ∧ B.RunsAt ε b := by
  obtain ⟨J,normal,hA,hB,_⟩ := h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds J.pos)]
    with ε ep es
  obtain ⟨a,ha⟩ := normal.at_ray zero ep es 0 p.source
  obtain ⟨b,hb⟩ := normal.at_ray zero ep es 1 p.target
  exact ⟨a,b,(A.full.runs_iff hA).mpr ha,(B.full.runs_iff hB).mpr hb⟩

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.local_steps
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.constant
end
