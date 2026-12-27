import JSP1045.PrymNearSteps

/-! Existence and gluing of local synchronization.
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
    {x y : D.Pt} {zero : o.ψ Z.C.t = 0}
    [StiffGeometry]
    (dim : ∀ x, X.U.π.rdim x = 1)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f x)

omit [StiffGeometry] in
theorem TimeAxis.join {a b : Z.TimeAxis} (e : a.y.val = b.y.val) :
    ∃ J : Ribbon Z.C.forget.pt (Near.time Z.C),
      (∀ i, J.j (i,0) = a.y.val) ∧ a = Z.onAxis J 0 ∧ b = Z.onAxis J 1 := by
  rcases a with ⟨u,y,A⟩
  rcases b with ⟨v,w,B⟩
  have hv : u = v := y.prop.symm.trans ((congrArg Z.C.forget.pt e).trans w.prop)
  subst v
  have hy : y = w := Subtype.ext e
  subst w
  obtain ⟨J,j,s,t,_⟩ := A.join B
  exact ⟨J,j,TimeAxis.eq fun z => (s z).symm,TimeAxis.eq fun z => (t z).symm⟩

include dim base in
theorem at_scope {J : Ribbon Z.C.forget.pt (Near.time Z.C)}
    (W : Windows F.curve.π.pt F.flip.hom.pt J) (del : W.Deletes (Z.retained F))
    (i : I) (e : J.j (i,0) = Z.C.Y.H.seat (o.pt x)) :
    ∃ A : Z.Scope F E o f x, A.axis = Z.onAxis J i := by
  obtain ⟨A,_⟩ := Z.actual_endpoint F W dim del i
  have eq : Z.pointAt (seat J i) = f x := (congrArg Z.pointBase e).trans (base _)
  obtain ⟨g,hg⟩ := Z.view_at F E (slice J i) _ eq
  let a := slice J i
  have := F.separated
  obtain ⟨V,hv,l⟩ := A.comparison (F.nodal a (Z.bar_dim dim))
    (Z.invol_section F a) (F.exchange_chart a (Z.bar_dim dim))
  exact ⟨⟨Z.onAxis J i,e,A,g,fun _ => (hg _).1,fun _ => (hg _).2,V,hv,l⟩,rfl⟩

omit [StiffGeometry] in
theorem scope_zero (zero : o.ψ Z.C.t = 0) (x : D.Pt) :
    Near.time Z.C (Z.C.Y.H.seat (o.pt x)) = 0 := by
  unfold Near.time
  rw [Sp.eval_raw]
  change (Sp.pt (o.pt x).toRingHom).toRingHom Z.C.t = _
  rw [Sp.toRingHom_pt]
  change x (o.ψ Z.C.t) = _
  rw [zero,map_zero]

include dim base in
theorem local_steps (F : WholeCover Z.W Z.u Z.C) (E : Z.Split) (zero : o.ψ Z.C.t = 0)
    (x : D.Pt) : ∃ V ∈ 𝓝 x, ∀ u v (p : Path u v), range p ⊆ V →
      ∃ (A : Z.Scope F E o f u) (B : Z.Scope F E o f v), A.Step B p := by
  let l := Z.C.Y.H.seat.comp o.pt
  obtain ⟨V,hV,t⟩ := Z.whole_motion F E dim _ (scope_zero zero x)
  refine ⟨_,l.continuous.continuousAt.preimage_mem_nhds hV,fun u v p hp => ?_⟩
  obtain ⟨J,W,n,d,T,ht,_,m⟩ := t (l.comp p.toContinuousMap)
    (fun i => hp (mem_range_self i)) (fun i => scope_zero zero _)
  obtain ⟨A,hA⟩ := at_scope (E := E) dim base W d 0
    ((n 0).trans (congrArg l p.source))
  obtain ⟨B,hB⟩ := at_scope (E := E) dim base W d 1
    ((n 1).trans (congrArg l p.target))
  exact ⟨A,B,J,n,hA,hB,W,d,T,ht,m⟩

include dim in
theorem Scope.constant (zero : o.ψ Z.C.t = 0) (A B : Z.Scope F E o f x) :
    A.Step B (Path.refl x) := by
  have := F.separated
  let s := Z.C.Y.H.seat (o.pt x)
  obtain ⟨V,hV,t⟩ := Z.whole_motion F E dim s (scope_zero zero x)
  obtain ⟨J,W,n,d,_⟩ := t (ContinuousMap.const I s) (fun _ => mem_of_mem_nhds hV)
    (fun _ => scope_zero zero x)
  obtain ⟨R,e,l,r⟩ := TimeAxis.join (A.center.trans B.center.symm)
  have norm (i) := (e i).trans A.center
  obtain ⟨U,g⟩ := d.change (R := R) (fun i => (n i).trans (norm i).symm)
  obtain ⟨T,ht,_,mot⟩ := U.motion (StiffGeometry.proper F.curve.π)
    (F.whole_good (Z.bar_dim dim))
  exact ⟨R,norm,l,r,U,g,T,ht,mot⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.local_steps
#print axioms JSP1045.Prym.MarkedSmoothing.Scope.constant
