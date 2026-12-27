import JSP1045.PrymNodePencilRead
import JSP1045.PrymNodeDiscMeasure

/-! Specialize the algebraic pencil to a neck, including its two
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

theorem PencilRead.neck [Smooth Y.π] (dim : ∀ i, Y.π.rdim i = 1)
    (h : PencilRead (P := P) q t c p y m A H B G g Neck.time β C)
    (sw : ∀ᶠ z in 𝓝 0, G z.swap = G z)
    (hk : k ∈ invariants) (hc : ∀ i, C i ∈ invariants)
    (root : ∀ᶠ z in 𝓝 (0:D), Neck.time z ≠ 0 →
      z.1-z.2 = k z * (g z).eval (L v * y))
    (hs : P.bar.X.RegAt (G 0).support s)
    (ha : P.bar.X.RegAt (G 0).support a)
    (hd : P.bar.X.RegAt (G 0).support d)
    (hb : ∀ i, P.bar.X.RegAt (G 0).support (b i))
    (e : ∀ᶠ u in 𝓝 (G 0).support, InBasis P.bar v s A a u ∧ InBasis P.bar v s H d u ∧
      ∀ i, InBasis P.bar v s (B i) (b i) u) :
    ReadsRoot Y g β m k (numerator k (E a) (E d) (fun i => E (b i)) C) (E s)
      (L v * y) (p.hom.rawMap (scalarPencil (P := P) t c X q.hom a d b)) (L s) := by
  have read := fun {u} (hu : P.bar.X.RegAt (G 0).support u) =>
    reading_mem (P := P) h.extendsTo sw hu
  have n := numerator_mem k (E a) (E d) (fun i => E (b i)) C hk
    (read ha) (read hd) (fun i => read (hb i)) hc
  refine ⟨n.1,(read hs).1,?_⟩
  filter_upwards [n.2,(read hs).2,root,h.expansion hs e] with z hn hsw hr he
  refine ⟨hn,hsw,fun nz => ?_⟩
  obtain ⟨hol,base,num,par,rs,rm,eq⟩ := he nz
  exact ⟨hol,base,hr nz,congrArg (k z * ·) num,par,rs,rm,Y.π.smoothAt _,dim _,eq⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.PencilRead.neck
