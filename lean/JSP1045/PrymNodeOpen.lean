import JSP1045.PrymNodeIncidence
import JSP1045.PrymVanRemoval
import OAI.NumberTheory.Transcendence.Geo.An.QLine

/-! Path lifting through successive complements of analytic zero sets.
In particular one may choose a trivializing chart, divide by a two-point
determinant, and finally impose open conditions on the parameters. -/
noncomputable section
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence Betti Analytic
open Set

variable {A B M : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace M]

def PathsOnto (p : C(A,B)) : Prop :=
  ∀ x y : A, ∀ γ : Path (p x) (p y), ∃ q : Path x y, (q.map p.continuous).Homotopic γ

lemma PathsOnto.comp {p : C(B,M)} {q : C(A,B)} (hp : PathsOnto p) (hq : PathsOnto q) :
    PathsOnto (p.comp q) := by
  intro x y γ
  obtain ⟨r,h⟩ := hp (q x) (q y) γ
  obtain ⟨t,ht⟩ := hq x y r
  exact ⟨t,(ht.map p).trans h⟩

lemma PathsOnto.connected [PathConnectedSpace B] {p : C(A,B)}
    (hp : PathsOnto p) (a : A) : PathConnectedSpace A := by
  refine ⟨⟨a⟩,fun x y => ?_⟩
  obtain ⟨q,_⟩ := hp x y (PathConnectedSpace.somePath _ _)
  exact ⟨q⟩

variable [Plots M] [CManifold M]

lemma PathsOnto.large {V : Set M} (h : HolLarge V) (o : IsOpen V) :
    PathsOnto (subVal V) := by
  intro x y γ
  obtain ⟨⟨q⟩,eq⟩ := Vanishing.large_paths h o x y (.mk γ)
  exact ⟨q,Path.Homotopic.Quotient.eq.mp eq⟩

lemma nonzero_large [ConnectedSpace M] {w : M → ℂ} (h : ∀ x, HolAt w x)
    {x : M} (hx : w x ≠ 0) : HolLarge {z | w z ≠ 0} := by
  let p := Sp.qLine ∘ w
  have hp (v) : HolAt p v := (Sp.regAt_qLine (w v)).comp (h v)
  let U := PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℚ)
  have eq : {z | w z ≠ 0} = {z | (p z).support ∈ U} := by
    ext z
    exact (show (p z).support ∈ U ↔ w z ≠ 0 from by
      rw [Sp.complex_support_mem]
      simp [p,Sp.qLine_apply]).symm
  rw [eq]
  apply HolLarge.scheme_preimage hp U.isOpen
  apply Scheme.pt.dense_hol_preimage hp U.isOpen
  exact ⟨x,(Set.ext_iff.mp eq x).mp hx⟩

omit [CManifold M] in
lemma open_nonzero {w : M → ℂ} (h : ∀ x, HolAt w x) : IsOpen {z | w z ≠ 0} :=
  isOpen_ne_fun (continuous_iff_continuousAt.mpr fun x => (h x).continuousAt) continuous_const

lemma PathsOnto.nonzero [ConnectedSpace M] {w : M → ℂ} (h : ∀ x, HolAt w x)
    {x : M} (hx : w x ≠ 0) : PathsOnto (subVal {z | w z ≠ 0}) :=
  .large (nonzero_large h hx) (open_nonzero h)

variable {S R : Scheme.{0}} {U D : SFT S} {Y : SFT R} {f : S ⟶ R}
    {T : Type} [TopologicalSpace T] {s : C(T,S.pt ℂ)} {x : T}
    (a : Incidence B D f s x) (b : Cart f U Y) (u : D ⟶ U)

theorem Incidence.from_open [PathConnectedSpace (Y.pt (f.pt (s x)))]
    [Nontrivial (D.pt (s x))] (h : PathsOnto (a.points b u)) : Sweeps b u s x := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne (D.pt (s x))
  obtain ⟨z,hz,hi,hj⟩ := a.atPair i j hij
  have := h.connected z
  exact a.sweeps b u hz hi hj (h z z)

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.PathsOnto.nonzero
#print axioms JSP1045.Prym.NodeOrbit.Incidence.from_open
