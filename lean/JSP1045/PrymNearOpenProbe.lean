import JSP1045.PrymNearOpenView
import JSP1045.PrymNearShared
import JSP1045.PrymNearScopes

/-! Open and compact tests with the same radial marking and the same specialization. -/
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
    (E₀ : Z.Split) (f₀ : C(D.Pt,(Sp Z.B.A).pt ℂ)) {x : D.Pt}

abbrev cutAt (x : D.Pt) (ax : Z.TimeAxis) :=
  Corners (F.proj ax.a) (F.exchange ax.a) (H.deleted x ax) (F.singular ax.a)

structure Probe (x : D.Pt) where
  full : Z.Scope F E₀ o f₀ x
  A : H.cutAt x full.axis
  V : Set ℂ
  hv : V ∈ 𝓝 (0:ℂ)
  gain : ∀ᶠ ε : ℝ in 𝓝[>] 0, Nonempty (A.Comparison V ε)

variable {H E₀ f₀}
    {P : InteriorCover Z.W Z.u Z.C}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) P.curve F.curve)
    (A : H.Probe E₀ f₀ x)
    {ε : ℝ} {zero : o.ψ Z.C.t = 0} {b : AtRay Z.C o zero x}

abbrev Probe.Test (ε : ℝ) := A.A.Comparison A.V ε
abbrev Probe.RunsAt (ε : ℝ) (b : AtRay Z.C o zero x) := A.full.RunsAt ε b
abbrev Probe.g := H.view A.full.center

def Probe.Reads (L : A.Test ε) (h : A.RunsAt ε b) (v : P.betti (Z.finish b))
    (w : (pair (glue (X := Y) E ha)).HB (f x) ℚ 1) :=
  L.Rel (F.readStar c A.full.axis.a (A.full.end_time h) v) (moved E ha (f x) A.g w)

theorem Probe.deck (v : (total (X := Y) E ha).pt (f x)) :
    (A.g ((switch E ha).an (f x) v)).val =
      F.exchange A.full.axis.a (A.g v).val := by
  let u := H.home.symm (placed v)
  have e : u.val.1 = x := H.back_over (placed v)
  have l : F.curve.π.pt (F.flip.hom.pt u.val.2) = Z.C.Y.H.seat (o.pt u.val.1) := by
    rw [← pt.pt_comp,F.flip.over]
    exact u.prop.1
  have keep : (u.val.1,F.flip.hom.pt u.val.2) ∈ H.keep := by
    by_contra h
    have t := H.fix _ _ l h
    rw [F.flip_inv _] at t
    apply h
    rw [← t]
    exact u.prop.2
  let w : H.OpenTrace := ⟨(u.val.1,F.flip.hom.pt u.val.2),l,keep⟩
  have k : H.home w = placed ((switch E ha).an (f x) v) := by
    have h := H.deck u w rfl rfl
    rw [show H.home u = placed v from H.home.apply_symm_apply _] at h
    exact Subtype.ext (Prod.ext ((H.over w).trans e) h)
  have q := H.home.symm_apply_apply w
  rw [k] at q
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun t => t.val.2) q)) rfl)

variable [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f₀ x)

include dim in
theorem Probe.shared : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ L : A.full.Test ε, ∀ R : A.Test ε, L.S = R.S := by
  have := F.separated
  exact A.full.A.shared A.A (F.nodal _ (Z.bar_dim dim)) A.full.hv A.hv

variable (H)

include dim in
theorem trim (U : Z.Scope F E₀ o f₀ x) :
    ∃ A : H.Probe E₀ f₀ x, A.full = U := by
  have := F.separated
  let a := U.axis.a
  have s := H.deleted_sub U.center
  have d := Z.bar_dim dim
  have sw := F.exchange_chart a d
  obtain ⟨A⟩ := corners (p := F.proj a) (d := F.exchange a)
    (F.singular_finite a d) s (fun x e => sw x (s e))
  obtain ⟨V,hv,l⟩ := A.comparison (F.nodal a d) (Z.invol_section F a) sw
  exact ⟨⟨U,A,V,hv,l⟩,rfl⟩

include dim base in
theorem at_axis (E₀ : Z.Split) (ax : Z.TimeAxis) (center : ax.y.val = Z.C.Y.H.seat (o.pt x)) :
    ∃ A : H.Probe E₀ f₀ x, A.full.axis = ax := by
  have := F.separated
  let a := ax.a
  have s := Z.deleted_sub F a
  have d := Z.bar_dim dim
  have sw := F.exchange_chart a d
  obtain ⟨A⟩ := corners (p := F.proj a) (d := F.exchange a)
    (F.singular_finite a d) s (fun x e => sw x (s e))
  obtain ⟨V,hv,l⟩ := A.comparison (F.nodal a d) (Z.invol_section F a) sw
  have eq : Z.pointAt ax.y = f₀ x := (congrArg Z.pointBase center).trans (base _)
  obtain ⟨g,hg⟩ := Z.view_at F E₀ a _ eq
  let U : Z.Scope F E₀ o f₀ x :=
    ⟨ax,center,A,g,fun _ => (hg _).1,fun _ => (hg _).2,V,hv,l⟩
  obtain ⟨B,h⟩ := H.trim dim U
  exact ⟨B,congrArg Scope.axis h⟩

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.at_axis
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.shared
