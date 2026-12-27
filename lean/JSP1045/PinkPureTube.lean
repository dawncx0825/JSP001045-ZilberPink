import JSP1045.PinkPureWronskian
import JSP1045.PinkPureProper

/-! An extension chart may omit any subset of its compact parameter set,
with all its sections vanishing on the omitted part. The analytic zero
test gives a uniform finite list of jets on the retained part. -/

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open FormList FlagLinePower ZeroTests
variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}

structure Tube (L : FlagLine s) (Γ : Subgroup s.G) where
  κ : Type
  α : Type
  [fk : Fintype κ]
  [fa : Fintype α]
  R : (α → ℂ) →L[ℂ] (κ → ℂ)
  C : Set (κ → ℂ)
  U : Set (κ → ℂ)
  k : IsCompact C
  sub : U ⊆ C
  lift : (κ → ℂ) → (α → ℂ) → s.D
  iso : ∀ z ∈ U, HolIsoAt (lift z) 0
  ext : ∀ n, (high L n).formSpace Γ → (κ → ℂ) → ℂ
  an : ∀ z ∈ C, ∀ᶠ y in 𝓝 z, ∀ n f, AnalyticAt ℂ (ext n f) y
  frame : ∀ z ∈ U, ∀ n, ∀ᶠ v in 𝓝 (0 : α → ℂ), ∃ u : (high L n).m → ℂ,
    u ≠ 0 ∧ ∀ f : (high L n).formSpace Γ, ext n f (z + R v) • u = f.val (lift z v)

attribute [instance] Tube.fk Tube.fa

namespace Tube

variable (T : Tube L Γ)

def atPt (z : T.κ → ℂ) := T.lift z 0

abbrev tests (n : ℕ) := FormList.Family (high L n) Γ L.m

variable {n : ℕ} {z : T.κ → ℂ}

lemma ext_nz (hz : z ∈ T.U) (f : (high L n).formSpace Γ) :
    T.ext n f z ≠ 0 ↔ f.val (T.atPt z) ≠ 0 := by
  obtain ⟨u,h,e⟩ := (T.frame z hz n).self_of_nhds
  rw [atPt,← e f,map_zero,add_zero,smul_ne_zero_iff,and_iff_left h]

def vector (u : tests (L := L) (Γ := Γ) n) (z : T.κ → ℂ) (i) := T.ext n (u.f i) z

lemma rel (hz : z ∈ T.U) {u : tests (L := L) (Γ := Γ) n}
    (ne : u.g.val (T.atPt z) ≠ 0) :
    ∀ᶠ v in 𝓝 0, T.vector u (z + T.R v) =
      T.ext n u.g (z + T.R v) • (u.eval ∘ T.lift z) v := by
  filter_upwards [T.frame z hz n,(T.iso z hz).holAt.continuousAt.eventually
    ((((high L n).form u.g).hol _).continuousAt.eventually_ne ne)] with v hv nv
  obtain ⟨w,hw,eq⟩ := hv
  funext i
  apply smul_left_injective ℂ hw
  change T.ext n (u.f i) (z + T.R v) • w =
    (T.ext n u.g (z + T.R v) * ratio ((u.f i).val (T.lift z v)) (u.g.val (T.lift z v))) • w
  rw [eq,mul_comm,mul_smul,eq,ratio_smul ((high L n).form _) ((high L n).form _) nv]

def test (u : tests (L := L) (Γ := Γ) n) (p : (L.m → ℂ) →ₗ[ℂ] (T.α → ℂ)) :=
  minorTest T.R (T.vector u) (T.ext n u.g) p

lemma test_jet (hz : z ∈ T.U) (u : tests (L := L) (Γ := Γ) n) :
    (∃ p, T.test u p z ≠ 0) ↔ u.Jet (T.atPt z) := by
  by_cases ne : u.g.val (T.atPt z) ≠ 0
  · have a := (T.an z (T.sub hz)).self_of_nhds
    have h : HolAt u.eval (T.atPt z) := regAt_pi.mpr fun i =>
      ratio_hol ((high L n).form _) ((high L n).form _) ne
    have an : AnalyticAt ℂ (T.vector u) z := analyticAt_pi_iff.mpr fun i => a n (u.f i)
    rw [FormList.Family.Jet,and_iff_right ne,← show T.lift z 0 = T.atPt z from rfl,
      ← (T.iso z hz).holImmersionAt_comp_iff]
    change HolAt u.eval (T.lift z 0) at h
    exact detect_jet (f := u.eval ∘ T.lift z) T.R an (a n _) (h.comp (T.iso z hz).holAt)
      (T.rel hz (u := u) ne) ((T.ext_nz hz _).mpr ne)
  · have e : T.ext n u.g z = 0 := not_ne_iff.mp (mt (T.ext_nz hz _).mp ne)
    simp [test,minorTest,e,FormList.Family.Jet,not_ne_iff.mp ne]

abbrev Index := Σ n, tests (L := L) (Γ := Γ) n × ((L.m → ℂ) →ₗ[ℂ] (T.α → ℂ))

theorem finite_jet [CManifold s.D] (p : Peak L) (w : SummableAction Γ) :
    ∃ t : Finset T.Index, ∀ z ∈ T.U, ∃ i ∈ t, i.2.1.Jet (T.atPt z) := by
  have an (x) (hx : x ∈ T.C) : ∀ᶠ y in 𝓝 x, ∀ i : T.Index,
      AnalyticAt ℂ (T.test i.2.1 i.2.2) y := by
    filter_upwards [T.an x hx] with y hy i
    exact minor_hol T.R (analyticAt_pi_iff.mpr fun j => hy _ (i.2.1.f j)) (hy _ _) _
  have e (z) (hz : z ∈ T.U) : ∃ i : T.Index, T.test i.2.1 i.2.2 z ≠ 0 := by
    obtain ⟨n,h⟩ := (peak_immersion p w (T.atPt z)).exists
    obtain ⟨u,j⟩ := family_of_tangent h
    obtain ⟨q,nz⟩ := (T.test_jet hz u).mpr j
    exact ⟨⟨n,u,q⟩,nz⟩
  obtain ⟨t,h⟩ := finite_nonzero (f := fun i : T.Index => T.test i.2.1 i.2.2) T.k an T.sub e
  refine ⟨t,fun z hz => ?_⟩
  obtain ⟨i,hi,hj⟩ := h z hz
  exact ⟨i,hi,(T.test_jet hz _).mp ⟨_,hj⟩⟩

end Tube
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.Tube.test_jet

#print axioms JSP1045.PinkBridge.Tube.finite_jet
