import JSP1045.PrymNodePencilRead
import JSP1045.PrymNodeFlatUniform

/-! Specialize the algebraic pencil to an ordinary chart, including its two
correction terms. The local parameter lives on the projected curve. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic
open Neck
local notation "D" => ℂ × ℂ
variable {K R : Type} [Field K] [CommRing R] {P : SNC K}
    {ι : Type} [Fintype ι] {X Y : SchFT R} {φ : K →+* R}
    {q : SFT.Cart (Sp.map φ) X P.bar} {t : R} {c : ι → R} {p : Y ⟶ X}
    {y : Y.X.Raw} {m : (omega Y).Raw}
    {A H : (omega P.bar).Raw} {B : ι → (omega P.bar).Raw}
    {G : D → P.bar.X.pt ℂ} {g : D → Y.X.pt ℂ}
    {β : ℂ → (Sp R).pt ℂ} {C : ι → D → ℂ}
    {v s a d : P.bar.X.Raw} {b : ι → P.bar.X.Raw} {k : D → ℂ}
local notation "E" => reading (P := P) G
local notation "L" => fun r => p.hom.rawMap (q.hom.rawMap r)

theorem PencilRead.flat
    (h : PencilRead (P := P) q t c p y m A H B G g Prod.snd β C)
    (hk : AnalyticAt ℂ k 0) (nk : k 0 ≠ 0) (hc : ∀ i, AnalyticAt ℂ (C i) 0)
    (root : ∀ᶠ z in 𝓝 (0:D), z.2 ≠ 0 → k z = (g z).eval (L v * y))
    (hs : P.bar.X.RegAt (G 0).support s)
    (ha : P.bar.X.RegAt (G 0).support a)
    (hd : P.bar.X.RegAt (G 0).support d)
    (hb : ∀ i, P.bar.X.RegAt (G 0).support (b i))
    (e : ∀ᶠ u in 𝓝 (G 0).support, InBasis P.bar v s A a u ∧ InBasis P.bar v s H d u ∧
      ∀ i, InBasis P.bar v s (B i) (b i) u) :
    ReadsFlat Y g β m (polyValue Prod.snd C (E a) (E d) (fun i => E (b i)) / k) (E s)
      (L v * y) (p.hom.rawMap (scalarPencil (P := P) t c X q.hom a d b)) (L s) := by
  have read := fun {u} (hu : P.bar.X.RegAt (G 0).support u) =>
    reading_analytic (P := P) h.extendsTo hu
  have sum : AnalyticAt ℂ (∑ i, C i * E (b i)) 0 := by
    exact Finset.analyticAt_sum _ fun i _ => (hc i).mul (read (hb i))
  have pol : AnalyticAt ℂ (polyValue Prod.snd C (E a) (E d) (fun i => E (b i))) 0 :=
    ((read ha).sub (analyticAt_snd.mul (read hd))).sub ((analyticAt_snd.pow 2).mul sum)
  refine ⟨pol.div hk nk,read hs,?_⟩
  filter_upwards [root,h.expansion hs e,hk.continuousAt.eventually (eventually_ne_nhds nk)]
    with z hr he hn nz
  obtain ⟨hol,base,num,par,rs,_,eq⟩ := he nz
  refine ⟨hol,base,(hr nz).symm.trans_ne hn,?_,par,rs,eq⟩
  rw [← hr nz,Pi.div_apply,mul_div_cancel₀ _ hn,num]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.PencilRead.flat
