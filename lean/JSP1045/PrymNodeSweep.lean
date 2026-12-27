import JSP1045.PrymNodeRoots

/-! An equation in sections gives the required simultaneous motion
of all ordered pairs, with no prior choice of labels away from zero. -/
noncomputable section
set_option maxHeartbeats 375000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Set Scheme SFT
open OAI.NumberTheory.Transcendence Betti Analytic
open PeriodBounds.MarkedSystems

variable {K V : Hall} {p : Pass V (planeHall K)} {R : Scheme.{0}}
    {U D : SchFT V.A} {Y : SFT R} {f : Sp V.A ⟶ R}
    (r : Cart f U Y) (u : D ⟶ U) [IsPreimmersion u.hom]
    {L : Y.X.Line} {s c d : Y.X.Raw}

theorem polynomial_sweeps (t : Parameters p) (hs : L.Reg s) (hc : L.Reg c) (hd : L.Reg d)
    (sep : FiberSep Y (f.pt (V.seat V.a)) s c d ∅)
    (vert : ∀ z, f.pt (V.seat (t.param z)) = f.pt (V.seat V.a))
    (eq : ∀ z, ∀ y : U.pt (V.seat (t.param z)), y ∈ range u.pt ↔
      (r.hom.pt y.val).eval s + (r.hom.pt y.val).eval c * z.val.1 +
        (r.hom.pt y.val).eval d * z.val.2 = 0)
    [CManifold (Y.pt (f.pt (V.seat V.a)))]
    [PathConnectedSpace (Y.pt (f.pt (V.seat V.a)))]
    [Nontrivial (D.pt (V.seat V.a))] :
    Sweeps r u V.seat V.a := by
  let b := f.pt (V.seat V.a)
  let a := ratioPlane hs hc hd t b
  let j : D.pt (V.seat V.a) → Y.pt b := fun i => r.pt (u.pt i)
  have ji : Function.Injective j := r.pt_bijective.injective.comp (SFT.Hom.injective_pt _)
  have h0 (i) : (j i).val.eval s = 0 := by
    have hz := eq ⟨0,t.base⟩
    rw [t.center] at hz
    change (r.hom.pt (u.pt i).val).eval s = 0
    simpa only [Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero] using
      (hz (u.pt i)).mp ⟨i,rfl⟩
  have mem (i) : j i ∈ fiberZeros Y b s ∅ :=
    ⟨Set.notMem_empty _,((j i).val.eval_eq_zero_iff s).mp (h0 i)⟩
  let idx (i) : patch Y b d := ⟨j i,sep.den _ (mem i)⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (D.pt (V.seat V.a)))
  have paths := patch_paths hd (idx i₀)
  have : PathConnectedSpace (patch Y b d) := paths.connected (idx i₀)
  have : CManifold (patch Y b d) := cManifold_subtype (patch_open hd)
  suffices Nonempty (Slice r u V.seat V.a a) from this.some.sweeps
  refine ⟨⟨subVal _,paths.square,t.param,t.center,vert,idx,fun _ => rfl,?_,?_,?_⟩⟩
  · intro i
    change (j i).val.eval s / (j i).val.eval d = 0
    rw [h0,zero_div]
  · intro i l ne
    change (j i).val.eval c / (j i).val.eval d * 1 -
      1 * ((j l).val.eval c / (j l).val.eval d) ≠ 0
    rw [mul_one,one_mul,sub_ne_zero,Ne,div_eq_div_iff (sep.den _ (mem i)) (sep.den _ (mem l)),
      mul_comm ((j l).val.eval c)]
    exact sub_ne_zero.mp (sep.sep _ (mem i) _ (mem l) (ji.ne ne))
  · intro v y h
    obtain ⟨x,hx⟩ := (r.ptEquiv' (vert v)).surjective y.val
    have hv : r.hom.pt x.val = y.val.val := congrArg Subtype.val hx
    have root : x ∈ range u.pt := by
      apply (eq v x).mpr
      rw [hv]
      change y.val.val.eval s / y.val.val.eval d +
        v.val.1 * (y.val.val.eval c / y.val.val.eval d) + v.val.2 * 1 = 0 at h
      have hn : y.val.val.eval d ≠ 0 := y.property
      field_simp at h
      exact (by ring_nf at h ⊢;exact h)
    obtain ⟨i,rfl⟩ := root
    exact ⟨i,hv⟩

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.polynomial_sweeps
