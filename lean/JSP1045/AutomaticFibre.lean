import JSP1045.TwistChart
import JSP1045.LocalTarget

/-! The geometry of every conjugate fibre is obtained by base change.
Only the comparison with the marked variation remains pointwise. -/
noncomputable section
namespace JSP1045
open CategoryTheory AlgebraicGeometry Set Module Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

variable {G : AGp (Sp ℂ)} {d : G.SemiData} {Y O : Set (Points d)}
namespace Presentation
variable (p : Presentation d Y O)

lemma qmorph_b : QMorph p.b :=
  QMorph.pi fun i => QMorph.id.apply (p.ι i)

lemma neighbourhood (off : ZC ((p.D ∩ p.b ⁻¹' {p.t}) \ p.F))
    (σ : QGal) {z} (hz : z ∈ qconj σ '' p.F) :
    ∀ᶠ y in 𝓝 z, y ∈ p.D → p.b y = p.b z → y ∈ qconj σ '' p.F := by
  obtain ⟨x,hx,rfl⟩ := hz
  let C := (p.D ∩ p.b ⁻¹' {p.t}) \ p.F
  have h : qconj σ x ∉ qconj σ '' C := by
    rintro ⟨y,hy,e⟩
    exact hy.2 (by rwa [(qconjEquiv σ).injective e])
  filter_upwards [(conj_zc σ off).isClosed.isOpen_compl.eventually_mem h] with y hy yd eq
  have sub : qconj σ⁻¹ y ∈ p.D ∩ p.b ⁻¹' {p.t} := by
    refine ⟨p.dd σ⁻¹ yd,?_⟩
    change p.b (qconj σ⁻¹ y) = p.t
    rw [← p.qmorph_b.qconj_apply,eq,← p.qmorph_b.qconj_apply,qconj_inv_qconj]
    exact funext (p.fixed x hx)
  refine ⟨_,?_,qconj_qconj_inv σ y⟩
  by_contra hn
  exact hy ⟨_,⟨sub,hn⟩,qconj_qconj_inv σ y⟩

def AtConjugate (σ : QGal) : Prop :=
  ∀ k, ∀ x ∈ p.F, p.T.fst (qconj σ x) ∈ p.X.U k →
    let d' := d.baseChange (Sp.map σ.toAlgHom.toRingHom)
    ∀ v, expG d' v = twistAdd d d' σ (G.cart _) (p.j x) →
    ∃ A : Matrix (Option (BettiFrame.Index (G.baseChange (Sp.map σ.toAlgHom.toRingHom)))) p.X.n ℂ,
      Function.Surjective A.mulVecLin ∧
      (p.X.V.fiber (p.X.lift k (p.T.fst (qconj σ x)))).IsHom
        ((BettiFrame.data d').homology.markedMHS v) A

theorem fibre_of (off : ZC ((p.D ∩ p.b ⁻¹' {p.t}) \ p.F))
    (back : ∀ x ∈ p.F, x ∈ p.D → p.j x ∈ Y)
    (σ : QGal) (h : p.AtConjugate σ) : Nonempty (p.Fibre σ) := by
  let _ : Fact (ZLC p.F) := ⟨p.closed.zlc⟩
  let _ : Fact (ZLC (qconj σ '' p.F)) := ⟨(conj_zc σ p.closed).zlc⟩
  let d' := d.baseChange (Sp.map σ.toAlgHom.toRingHom)
  let c := G.cart (Sp.map σ.toAlgHom.toRingHom)
  let a := twistTransport d d' σ c
  let j' := fun y => a.e (p.j (qconj σ⁻¹ y))
  have eq : ∀ y ∈ p.F, a.e (p.j y) = j' (qconj σ y) := by
    intro y _
    simp only [j',qconj_inv_qconj]
  refine ⟨⟨_,d',a,j',conjugate_finite_chart σ c p.closed p.morph eq,eq,?_,?_⟩⟩
  · intro z hz _
    filter_upwards [p.neighbourhood off σ hz] with y hy yd byz
    refine ⟨hy yd byz,?_⟩
    obtain ⟨x,hx,rfl⟩ := hy yd byz
    exact ⟨p.j x,back x hx (by simpa using p.dd σ⁻¹ yd),eq x hx⟩
  · rintro k _ ⟨x,hx,rfl⟩ hs v hv
    exact h k x hx hs v (hv.trans (eq x hx).symm)
end Presentation
end JSP1045
