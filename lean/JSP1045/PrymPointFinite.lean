import JSP1045.PrymPointTower
import JSP1045.PrymPrincipalPath
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing

/-! At a generic complex point the H⁰ transport of a finite étale
family has finite image. We need no splitting cover: the underlying
function on geometric points determines all its torsion pullbacks. -/
noncomputable section
set_option maxHeartbeats 65000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Matrix Module Set Filter Function Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  IteratedPeriods IteratedPeriods.Etale Deep FrobWeight

variable {H : Hall} {s : H.Mark} {n : Type} [Fintype n] [DecidableEq n]
    {D : SchFT H.A} {m : Marking H n (single D) 0} {Y : ArithmeticSystem 2 H n}

theorem finite_zeroth [BettiMarkingLaws] [AlgebraicGeometry.Etale D.π] [IsProper D.π]
    (e : m.DefinesArithmeticTransport Y) (inj : Injective (H.eval s)) :
    (range (Y.tr s s)).Finite := by
  let x := H.port (H.loc s)
  let A := D.baseChange x.hom
  let a : SFT.Cart x.hom A D := D.cart x.hom
  have : AlgebraicGeometry.Etale A.π :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) a.pb inferInstance
  have : IsProper A.π := MorphismProperty.of_isPullback (P := @IsProper) a.pb inferInstance
  have : LocallyQuasiFinite A.π := by
    constructor
    intro U hU V hV hVU
    let := (A.π.appLE U V hVU).hom.toAlgebra
    have := (AlgebraicGeometry.Etale.etale_appLE (f := A.π) hU hV hVU).toAlgebra
    exact inferInstanceAs (Algebra.QuasiFinite Γ(x.idx.sp, U) Γ(A.X, V))
  have : Finite A.X := by
    apply finite_univ_iff.mp
    exact (A.π.finite_preimage_singleton (Classical.arbitrary x.idx.sp)).subset
      (fun _ _ => Subsingleton.elim _ _)
  let φ (g : EtEmbedding x x) : A.X → A.X := fun t => (a.act (Sp.map g.hom) g.comm).hom t
  let : Nonempty (EtEmbedding x x) := ⟨EtEmbedding.id x⟩
  refine (finite_range (fun z : A.X → A.X => Y.tr s s (invFun φ z).path)).subset ?_
  rintro _ ⟨r,rfl⟩
  obtain ⟨σ,h,rfl⟩ := H.via_full inj inj r
  let g : EtEmbedding x x := H.carrier σ.toRingHom h
  have hh : φ (invFun φ (φ g)) = φ g := invFun_eq (mem_range_self g)
  exact ⟨φ g,zeroth_same_action e a _ g (congrFun hh)⟩

theorem open_zeroth [BettiMarkingLaws] [AlgebraicGeometry.Etale D.π] [IsProper D.π]
    (e : m.DefinesArithmeticTransport Y) (inj : Injective (H.eval s)) :
    ∀ᶠ r in 𝓝 (1 : H.Route (H.loc s) (H.loc s)), Y.tr s s r = 1 := by
  have cl := ((finite_zeroth e inj).sdiff (t := {1})).isClosed
  have t := (Y.continuous_tr s s).continuousAt.preimage_mem_nhds
    (cl.isOpen_compl.mem_nhds (show Y.tr s s 1 ∈ (range (Y.tr s s) \ {1})ᶜ from
      fun h => h.2 (Y.tr_refl s)))
  exact eventually_of_mem t fun r hr => Classical.byContradiction fun h => hr ⟨mem_range_self r,h⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.open_zeroth
