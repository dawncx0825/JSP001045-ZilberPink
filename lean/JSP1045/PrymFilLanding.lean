import JSP1045.PrymOpenSurvival
import JSP1045.PrymFilRetain

/-! The nonzero restriction of a prescribed unit class in the
actual compact and open central models of the same smoothing. -/
noncomputable section
set_option maxHeartbeats 380000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central OpenBundle MarkedSmoothing Near

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {D : F.CompleteSplit} {E : F.Split}
    {L T : Hall} {Y : SNC L.A} {ι : Type} {y : ι → (base (Sp L.A) ⟶ Y.U)}
    {n : ℕ} {Z : MarkedSmoothing Y y n} {A : WholeCover Z.W Z.u Z.C}
    {o : Hom T Z.C.Y.H} {q : Pass T F.a.J}
    {D' : Z.CompactSplit} {B : A.Face Z.m.transverse.sr D' o.ψ}
    {k : Cart (Sp.map q.ψ) B.Z F.Z.bar}
    {c : Common k D F.m.transverse.sr B.E (Z.m.transverse.sr.pull B.b.hom)}
    (R : F.Landing D E Z A o q B k c)
    {x : T.Pt} {ax : Z.TimeAxis} (center : ax.y.val = Z.C.Y.H.seat (o.pt x))


namespace Landing

variable {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    (U : R.face.Probe E₀ f₀ x)
    {l : Type} [Fintype l]
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)

theorem retained (dim : ∀ i, X.U.π.rdim i = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (χ : (nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x) → ℚ)
    {x₁ x₂ : (nodes (X := F.Z.U) E F.regular).pt (F.targetMap q x)}
    (diff : ∀ z w, (glue D F.m.transverse.sr).an (F.targetMap q x) z =
        F.Z.j.an _ ((glue E F.regular).an _ x₁) →
      (glue D F.m.transverse.sr).an (F.targetMap q x) w =
        F.Z.j.an _ ((glue E F.regular).an _ x₂) → χ w ≠ χ z) :
    letI := F.full_discrete D dim (F.targetMap q x)
    let z := nodeClass D F.m.transverse.sr (F.targetMap q x) χ
    z ≠ 0 ∧ forgetB _ ℚ 1 (glue D F.m.transverse.sr) z = 0 ∧
    ∃ w : l → ℚ, w ≠ 0 ∧ forgetB _ ℚ 1 (glue E F.regular) (θ w) = 0 ∧
      puncture (A.proj U.full.axis.a) (R.face.deleted x U.full.axis)
          (moved D F.m.transverse.sr (F.targetMap q x) (R.full U.full.center) z) =
        moved E F.regular (F.targetMap q x) U.g (θ w) := by
  let t := F.targetMap q x
  have := F.full_discrete D dim t
  have := HallTile.snc_connected X pc (F.a.proj.pt (q.pt x))
  let f := F.b.U.ptHomeo (F.a.proj.toHom.seat (q.pt x))
  have : PathConnectedSpace (F.Z.U.pt t) := f.symm.surjective.pathConnectedSpace f.symm.continuous
  obtain ⟨nz,hz,w,hw,nw,eq⟩ := retained_node D F.m.transverse.sr F.Z.j E (j := R.j)
    R.co t (x := x₁) (y := x₂) χ diff (PathConnectedSpace.somePath _ _)
  refine ⟨nz,hz,θ.symm w,fun h => nw (θ.symm.injective (h.trans (map_zero _).symm)),?_⟩
  rw [θ.apply_symm_apply]
  exact ⟨hw,puncture_into D F.m.transverse.sr F.Z.j E (j := R.j) t
    (R.full U.full.center) U.g (R.opens U.full.center) _ w eq⟩

end Landing
end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.retained
