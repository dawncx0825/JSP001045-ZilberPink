import JSP1045.MarkVertical
import JSP1045.MarkSpecialization

/-! One distinguished geometric fiber fixes the rank of an integral
Betti marking. Every other cartesian presentation over a complex point
of the same semiabelian group then has the required rational quotient. -/
noncomputable section
namespace JSP1045.BettiFrame.Family
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT
attribute [local instance] expTheory AGp.GeometryTheory.assemblyStep

variable {H : Hall} {G : AGp (Sp ℂ)} (d : G.SemiData) (P : SNC H.A)
    (y : Option (Fin 1) → (base (Sp H.A) ⟶ P.U))

/-- A single marked fiber, as an isomorphism after base change, respecting
the two sections. Neither section is required to be distinct. -/
def Presents (s : H.Mark) (x : G.ratPt) : Prop :=
  ∃ a : Cart (Sp.map (H.loc s).toRingHom) G.alg P.U,
    ∀ i, (Cart.base (Sp.map (H.loc s).toRingHom)).Comm a ((marked d x).markers i) (y i)

variable {d P y} {s : H.Mark} {x : G.ratPt}

theorem Presents.cart (h : Presents d P y s x) :
    ∃ f : Along (marked d x).cell (P.U.markCell y) (Sp.map (H.loc s).toRingHom), f.IsCart := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := markMap_square_cart _ a ha
  exact ⟨Along.pairCart _ _ _ _ hb, Along.isCart_pairCart hb⟩

variable [BettiMarkingLaws]

theorem Presents.integral {u : LieG G} (h : Presents d P y s x) (hu : G.exp q u = x) :
    ∃ m : Marking H (Option (Index G)) (P.U.markCell y) 1, m.Lattice := by
  obtain ⟨f,hf⟩ := h.cart
  let e := hol_pt_comp (RingHom.id_comp (H.loc s).toRingHom)
  let b := (cellBasis d hu).map (hf.pullBEquiv ℚ 1 e).symm
  have hX := BettiMarkingLaws.solid (compatible P y)
  obtain ⟨m,-,-⟩ := BettiMarkingLaws.marking hX s b
  exact BettiMarkingLaws.lattice_same hX m

variable [Geo.Mixed] [FrameMixed] [Resolution] [Geo.Extraction]

omit [BettiMarkingLaws] in
theorem Presents.quotient {p : ℕ} [Fact p.Prime] {u : LieG G}
    (h : Presents d P y s x) (hu : G.exp q u = x)
    {m : Marking H (Option (Index G)) (P.U.markCell y) 1}
    {R : HodgeSystem p H (Option (Index G))} (hR : m.DefinesRail R)
    {k : Type} [Fintype k] [DecidableEq k] (T : MHS k) :
    ∃ A : Matrix (Option (Index G)) (Option (Index G) ⊕ k) ℂ,
      Function.Surjective A.mulVecLin ∧
      ((R.fiber s).dual.sum T).IsHom ((data d).homology.markedMHS u) A := by
  obtain ⟨f,hf⟩ := h.cart
  exact vertical_augmented d hu hf (hR.mhs s) T

theorem Presents.family {u : LieG G} (h : Presents d P y s x) (hu : G.exp q u = x) :
    ∃ m : Marking H (Option (Index G)) (P.U.markCell y) 1, m.Lattice ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], ∃ R : HodgeSystem p H (Option (Index G)),
        m.DefinesRail R ∧ R.Integral ∧ R.BettiIntegral ∧
        ∀ (t : H.Mark) (v : LieG G), Presents d P y t (G.exp q v) →
        ∀ {k : Type} [Fintype k] [DecidableEq k] (T : MHS k),
          ∃ A : Matrix (Option (Index G)) (Option (Index G) ⊕ k) ℂ,
            Function.Surjective A.mulVecLin ∧
            ((R.fiber t).dual.sum T).IsHom ((data d).homology.markedMHS v) A := by
  obtain ⟨m,hm⟩ := h.integral hu
  refine ⟨m,hm,?_⟩
  intro p _
  obtain ⟨R,hR,hI,hB⟩ := rail_of_marking P y m hm p
  exact ⟨R,hR,hI,hB,fun t v ht => ht.quotient (u := v) rfl hR⟩

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.Presents.family

