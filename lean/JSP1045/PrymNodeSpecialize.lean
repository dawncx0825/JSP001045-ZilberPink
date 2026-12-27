import JSP1045.PrymNodePencilBasis
import JSP1045.PrymNeckNumerator

/-! Specialization of a relative pencil in one coordinate, computed
before passing to any limits. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic
variable {K R : Type} [Field K] [CommRing R] {P : SNC K}
    {ι : Type} [Fintype ι] {X Y : SchFT R} {φ : K →+* R}
    (q : SFT.Cart (Sp.map φ) X P.bar) (t : R) (c : ι → R) (p : Y ⟶ X)

lemma eval_scalarPencil (z : Y.X.pt ℂ)
    (a d : P.bar.X.Raw) (b : ι → P.bar.X.Raw) (u : P.bar.X.pt ℂ)
    (h : q.hom.pt (p.hom.pt z) = u)
    (τ : ℂ) (l : ι → ℂ)
    (ht : (Y.π.pt z).toRingHom t = τ)
    (hc : ∀ i, (Y.π.pt z).toRingHom (c i) = l i) :
    z.eval (p.hom.rawMap (scalarPencil (P := P) t c X q.hom a d b)) =
    u.eval a - τ * u.eval d - τ^2 * ∑ i, l i * u.eval (b i) := by
  have e : X.π.pt (p.hom.pt z) = Y.π.pt z := by rw [← pt.pt_comp,p.over]
  rw [← pt.eval_pt]
  simp only [scalarPencil,map_sub,map_mul,map_sum,map_pow,Hom.eval_spCoord,e,ht,hc,
    ← pt.eval_pt q.hom,h]

local notation "D" => ℂ × ℂ
def reading (G : D → P.bar.X.pt ℂ) (u : P.bar.X.Raw) (z : D) := (G z).eval u

lemma reading_analytic {G : D → P.bar.X.pt ℂ} {u : P.bar.X.Raw}
    (hG : HolAt G 0) (hu : P.bar.X.RegAt (G 0).support u) :
    AnalyticAt ℂ (reading (P := P) G u) 0 := ((pt.regAt_eval hu).comp hG).analyticAt

lemma reading_mem {G : D → P.bar.X.pt ℂ} {u : P.bar.X.Raw}
    (hG : HolAt G 0) (sw : ∀ᶠ z in 𝓝 0, G z.swap = G z)
    (hu : P.bar.X.RegAt (G 0).support u) :
    reading (P := P) G u ∈ Neck.invariants :=
  ⟨reading_analytic (P := P) hG hu,sw.mono fun _ e => congrArg (fun z => z.eval u) e⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.eval_scalarPencil
#print axioms JSP1045.Prym.Graph.reading_mem
