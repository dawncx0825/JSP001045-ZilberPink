import JSP1045.PinkPolarTube
import JSP1045.PinkPolarSink
import JSP1045.PinkJacobiCore

/-! Reduction of a mixed domain to the descent problem on its reductive
quotient. One vertical step reaches the real central slice. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel ThetaSpace Filter Set Topology JSP1045.Jacobi
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets ComplexConjugate

namespace PolarOrigin
variable {m n : PointedDomain} (O : PolarOrigin m) {q : m.Hom n}

theorem reduction (hq : q.φ.RQ) (K : m.Level) (nk : DefinedOver.LevelNeat K.val)
    (J : n.Level) {T : Set n.dom} (ht : IsCompact T)
    (d : n.dom → ℕ) (bd : ∀ x, ∃ N, ∀ᶠ y in 𝓝 x, d y ≤ N)
    (core : ∀ y, d y = 0 → ∃ k ∈ n.Gamma J, n.act k y ∈ T)
    (a : n.dom → ℂ → n.dom)
    (ha : ∀ y, d y ≠ 0 → a y 1 = y ∧ (∀ z : ℂ, -1 < z.re → HolAt (a y) z) ∧
      ∀ t : ℝ, d (a y (t * Complex.I)) < d y) :
    ∃ D : Reduction m.dom, D.vert = O.sink ∧ D.n = d ∘ q.onDom ∧
      (∀ x, ∃ g ∈ m.Gamma K, D.fold x = m.act g x) ∧
      (∀ x z, O.T (D.horiz x z) = O.T x) ∧
      (∀ x, D.n x ≠ 0 → ∀ z : ℂ, -1 < z.re →
        HolAt (D.horiz x) z ∧ q.onDom (D.horiz x z) = a (q.onDom x) z) := by
  classical
  letI : BasisBounds.{0} := Jacobi.reductionBases
  let R := {x : m.dom | ∀ i j, (O.center x i j).im = 0}
  let l := d ∘ q.onDom
  have lift (x : m.dom) : ∃ b : ℂ → m.dom, b 1 = x ∧ (∀ z, O.T (b z) = O.T x) ∧
      (l x ≠ 0 → ∀ z : ℂ, -1 < z.re → HolAt b z ∧ q.onDom (b z) = a (q.onDom x) z) := by
    by_cases n : l x = 0
    · exact ⟨fun _ => x,rfl,fun _ => rfl,fun w => (w n).elim⟩
    obtain ⟨e,h,-⟩ := ha _ n
    obtain ⟨b,c,t,p⟩ := O.lift_half hq x h e.symm
    exact ⟨b,c,t,fun _ => p⟩
  choose b b1 bt bh using lift
  obtain ⟨L,kL,fold⟩ := O.tube_compact hq K nk J ht 0
  have pick (x : m.dom) : ∃ g ∈ m.Gamma K, x ∈ R → l x = 0 → m.act g x ∈ L := by
    by_cases z : x ∈ R ∧ l x = 0
    · obtain ⟨g,hg,e⟩ := fold x (core _ z.2) (fun i j => by simp [z.1 i j])
      exact ⟨g,hg,fun _ _ => e⟩
    exact ⟨1,(m.Gamma K).one_mem,fun h v => (z ⟨h,v⟩).elim⟩
  choose g hg gh using pick
  refine ⟨⟨L,kL,R,O.sink,fun x => spike_one x _,O.sink_real,l,?_,?_,b,
    fun x _ _ => b1 x,?_,fun x => m.act (g x) x,gh⟩,rfl,rfl,fun x => ⟨_,hg x,rfl⟩,bt,bh⟩
  · intro x
    obtain ⟨N,hN⟩ := bd (q.onDom x)
    exact ⟨N,(q.cont.tendsto x).eventually hN⟩
  · intro x t
    exact le_of_eq (congrArg d (spike_pure hq x (O.needle_mem x) (t * Complex.I)))
  · intro x hx ne t
    have p := (bh x ne (t * Complex.I) (by simp)).2
    refine ⟨fun i j => ?_,?_⟩
    · rw [O.center_fixed (bt x _)]
      exact hx i j
    · change d (q.onDom (b x (t * Complex.I))) < d (q.onDom x)
      rw [p]
      exact (ha _ ne).2.2 t

lemma unit_back {I : Type} {u v : I → ℂ} {c : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (e : b * ‖c‖ = a) (f : v = c • u) :
    ∃ s : ℂ, ‖s‖ ≤ 1 ∧ (a : ℂ) • u = s • ((b : ℂ) • v) := by
  have ne : (b : ℂ) * c ≠ 0 := norm_ne_zero_iff.mp (by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.le,e]; exact ha.ne')
  refine ⟨(a : ℂ) / ((b : ℂ)*c),?_,?_⟩
  · rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le,e,div_self ha.ne']
  · rw [f,smul_smul (b : ℂ),smul_smul,div_mul_cancel₀ _ ne]

variable {p : Middle m} {A : PolarFamily p}
    (D : ∀ i, DarbouxChart (A.form i)) [BasisBounds.{0}] (G : Grid (D none).g)

theorem weighted_level {U : Set m.P.af} (hu : U ∈ 𝓝 1) :
    ∃ K : m.Level, DefinedOver.LevelNeat K.val ∧ (K.val : Set m.P.af) ⊆ U ∧
      ∀ g ∈ m.Gamma K, ∀ x : m.dom,
        (∀ i, ∃ s : ℂ, ‖s‖ ≤ 1 ∧ weighted (O.middleRaw D G i) (weight D i) x =
          s • weighted (O.middleRaw D G i) (weight D i) (m.act g x)) ∧
        (∀ l, ∃ s : ℂ, ‖s‖ ≤ 1 ∧
          weighted (O.centerRaw D G l) (weight D none * weight D (some l)) x =
          s • weighted (O.centerRaw D G l) (weight D none * weight D (some l)) (m.act g x)) := by
  obtain ⟨K,nk,s,h⟩ := O.factor_level D G hu
  refine ⟨K,nk,s,fun g hg x => ⟨fun i => ?_,fun l => ?_⟩⟩
  · obtain ⟨c,e,f⟩ := (h g hg x).1 i
    exact unit_back (weight_pos D i x) (weight_pos D i (m.act g x)) e f
  · obtain ⟨c,e,f⟩ := (h g hg x).2 l
    exact unit_back (mul_pos (weight_pos D none x) (weight_pos D (some l) x))
      (mul_pos (weight_pos D none _) (weight_pos D (some l) _)) e f

end PolarOrigin
#print axioms PolarOrigin.weighted_level
#print axioms PolarOrigin.reduction
#print axioms PolarOrigin.unit_back
end JSP1045.PinkBridge
