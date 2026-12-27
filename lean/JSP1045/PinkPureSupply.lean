import JSP1045.PinkPurePatch
import JSP1045.PinkGrowthPure
import JSP1045.PinkPolarModel

/-! Two concrete inputs for the prime case. The domains on which one
compares sections may be chosen before refining the arithmetic level. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower JSP1045.PinkGrowth

def PrimeTubes : Prop :=
  ∀ (m : PointedDomain) (_ : m.Prime) (l : m.PureDomainData) (L : FlagLine l.directStage)
    (_ : Peak L) (K : m.Level), m.IntegralNeat K → HasTubes L (m.deck K)

def PrimePatches : Prop :=
  ∀ (m : PointedDomain) (_ : m.Prime) (l : m.PureDomainData) (L : FlagLine l.directStage)
    (_ : Peak L) (K : m.Level), m.IntegralNeat K →
    ∃ (N : m.Level) (I : Type) (_ : Finite I) (U : I → Set m.dom),
      (∀ i, LocalControl L N (U i)) ∧ (∀ y : m.dom, ∃ i, ∃ g ∈ m.deck K, g • y ∈ U i)

theorem supply_of_patches (a : PrimeTubes) (b : PrimePatches) : PrimeSupply := by
  intro m q l L p K w
  have := m.manifold
  obtain ⟨N,I,fi,U,c,t⟩ := b m q l L p K w
  obtain ⟨J,h,bd⟩ := LocalControl.global c t p w
  obtain ⟨R,fr,T,v⟩ := a m q l L p J (w.mono h)
  obtain ⟨n,F,e⟩ := (v.proper p (pure_summable l (w.mono h))
    (fun n => prime_finite q J (high L n)) bd).exists
  exact ⟨J,n,F,h,e⟩

theorem PrimeTubes.tests (a : PrimeTubes) {m : PointedDomain} (q : m.Prime)
    {l : m.PureDomainData} {L : FlagLine l.directStage} (p : Peak L)
    {K : m.Level} (w : m.IntegralNeat K) :
    ∀ᶠ n : ℕ in atTop,
      (∀ x y, (∀ g ∈ m.deck K, g • x ≠ y) → (high L n).Sep (m.deck K) x y) ∧
      ∃ F : FormSystem (high L n) (m.deck K), ∀ x, ∃ i, (F.f i).val x ≠ 0 := by
  have := m.manifold
  obtain ⟨I,fi,T,t⟩ := a m q l L p K w
  exact t.tests p (pure_summable l w) (fun n => prime_finite q K (high L n))

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.supply_of_patches
#print axioms JSP1045.PinkBridge.PrimeTubes.tests
