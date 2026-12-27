import JSP1045.PrymOpenRay
/-! Specialization to the inner family on the originally specified
section. The same total smoothing supports both central comparisons. -/
noncomputable section
set_option maxHeartbeats 1400000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central Near

variable {K T V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (q : Pass T F.a.J)
    (eq : (e.comp A.p).comp g = G.a.zero.comp q)
    (hm : M'.m = forgetMarks F.m) (hl : G.b.bar.hom.lineMap M'.m.L = G.m.L)
    (D : F.CompleteSplit) (E : F.Split)
    {Z : MarkedSmoothing (K := A.genericGround) G.Z (unmarked G.Z) N}

variable [StiffGeometry]

private theorem choose_landing {L : Hall} {Y : SNC L.A} {ι : Type}
    {y : ι → (base (Sp L.A) ⟶ Y.U)} {n : ℕ} (J : MarkedSmoothing Y y n)
    (P : WholeCover J.W J.u J.C) (D' : J.CompactSplit)
    (o : Hom T J.C.Y.H) (B : P.Face J.m.transverse.sr D' o.ψ)
    (k : Cart (Sp.map q.ψ) B.Z F.Z.bar)
    (le : k.hom.lineMap F.m.L = B.b.hom.lineMap J.m.L)
    (s : k.hom.rawMap F.m.s = B.b.hom.rawMap J.m.s)
    (dim : ∀ x, X.U.π.rdim x = 1) :
    ∃ c : Common k D F.m.transverse.sr B.E (J.m.transverse.sr.pull B.b.hom),
      Nonempty (F.Landing D E J P o q B k c) := by
  obtain ⟨c⟩ := common_of_eq k D F.m.transverse.sr B.E (J.m.transverse.sr.pull B.b.hom) le s
  exact ⟨c,F.open_landing D E J P o q B k c dim⟩

include eq hm hl in
theorem on_section (dim : ∀ x, X.U.π.rdim x = 1)
    (P : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C)
    (D' : (A.smoothing he).CompactSplit) :
    ∃ (B : P.Face (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ)
      (k : Cart (Sp.map q.ψ) B.Z F.Z.bar)
      (c : Common k D F.m.transverse.sr B.E ((A.smoothing he).m.transverse.sr.pull B.b.hom)),
      k.hom = B.b.hom ≫ (G.liftBar e).hom ≫ G.b.bar.hom ∧
      Nonempty (F.Landing D E (A.smoothing he) P (A.narrow g) q B k c) := by
  let B := Classical.choice (P.face_cart (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ (A.narrow_zero he g))
  have kn := A.recover_line (Y := B.Z) he g q eq hm hl B.b
  let k := kn.choose
  have ready := choose_landing q D E (A.smoothing he) P D' (A.narrow g) B k
    kn.choose_spec.2.1 kn.choose_spec.2.2 dim
  exact ⟨B,k,ready.choose,kn.choose_spec.1,ready.choose_spec⟩

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.on_section
