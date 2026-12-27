import JSP1045.PrymDivTargetList
import JSP1045.PrymDivTable
import JSP1045.PrymDivMasks
import JSP1045.PrymDivPotentials
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 265000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence Geo Cell LogFam
variable {K R : Type} [Field K] [CommRing R] (P : SNC K)
    {L : P.bar.X.Line} {V : Opens P.bar.X}
    {s h : P.bar.X.Raw} {ι : Type} [Fintype ι] {v : ι → P.bar.X.Raw}
    {X Y : SchFT R} {φ : K →+* R}
    (q : SFT.Cart (Sp.map φ) X P.bar)
    (t : R) (c : ι → R) (p : Y ⟶ X) (y : Y.X.Raw)

variable [IsNoetherianRing R] [CharZero K] [Smooth X.π] [Smooth Y.π]
    [IsAffine P.U.X] [LogSch.DivisorFacts] [HodgeComparison]




open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients

variable {J : Hall} {k : ℕ} {Z : SchFT J.A} {δ : Z ⟶ Z} {B : Coeff J (Fin k)}
    {τ : J.A →+* R} (b : SFT.Cart (Sp.map τ) Y Z)
    (N : AntiMarking Z δ B.toArithmeticSystem)


/-- The smoothing forms come in three groups. The displayed graph
uses the first two. The distinguished vector is kept separately. -/
structure Entries {D : SchFT K} (j : D ⟶ P.U)
    (s h : P.bar.X.Raw) (v : ι → P.bar.X.Raw) (L : P.bar.X.Line)
    {I G : Type} (F : Set I) (z : I → (Cell.pair j).HD 1) (g : G → P.bar.X.Raw)
    (rg : ∀ i, P.bar.X.𝒪.RegOn V (g i)) {f : P.bar.X.Raw}
    (rf : P.bar.X.𝒪.RegOn (leftOpen P) f) where
  source : I → CechPair P (leftOpen P) V
  normal : ∀ i, Entry P q t c p y b N (source i) L s h v
  deleted : ∀ i, Entry P q t c p y b N (nodePair P (rg i) (leftOpen P)) L s h v
  anchor : Entry P q t c p y b N (anchorPair P rf V) L s h v
  point : ∀ i, pairForm j 1 (onOpen P (source i).left) 0 = z i
  hol : ∀ i ∈ F, FromGlobal (normal i).form.patch.realizedN

variable
    (r : RootUniversal (q.hom.lineMap L)
      (movingDisc (X := X) (P := P) t c q.hom s h v) p.hom y)
    (dim : ∀ x, P.U.π.rdim x = 1)
    (rs : L.Reg s) (rh : (L^2).Reg h) (rv : ∀ i, (L^2).Reg (v i))
    (bd : ∀ x, x ∉ Set.range P.j.hom → ¬ IsUnit (s x))
    (cover : (leftOpen P) ⊔ V = ⊤) (unit : ∀ x ∈ ((leftOpen P) ⊓ V : Opens P.bar.X), IsUnit (s x))
    (σ : K →+* ℂ)
    (measure : MeasuresAnti b B N)

include r dim rs rh rv bd cover unit σ measure in
theorem entries_exist (ha : IsAffineOpen (leftOpen P)) (hv : IsAffineOpen V)
    (hw : IsAffineOpen ((leftOpen P) ⊓ V))
    {D : SchFT K} [IsAffine D.X] [Etale D.π] [IsProjective D.π]
    (j : D ⟶ P.U) [IsClosedImmersion j.hom]
    {I G : Type} (F : Set I) (z : I → (Cell.pair j).HD 1)
    (hz : ∀ i ∈ F, z i ∈ (Cell.pair j).FD 1 1)
    (g : G → P.bar.X.Raw)
    (rg : ∀ i, P.bar.X.𝒪.RegOn V (g i)) {f : P.bar.X.Raw}
    (rf : P.bar.X.𝒪.RegOn (leftOpen P) f) :
    Nonempty (Entries P q t c p y b N j s h v L F z g rg rf) := by
  obtain ⟨w,a,e,hg⟩ := prepare_entries P q t c p y b N
    r dim rs rh rv bd cover unit σ measure ha hv hw j F z hz
  have u := prepare_entry P q t c p y b N r dim rs rh rv bd cover unit σ measure
  exact ⟨⟨w,a,fun i => Classical.choice (u (nodePair P (rg i) (leftOpen P))),
    Classical.choice (u (anchorPair P rf V)),e,hg⟩⟩

variable {D : SchFT K} {j : D ⟶ P.U}
    {I G : Type} {F : Set I} {z : I → (Cell.pair j).HD 1} {g : G → P.bar.X.Raw}
    {rg : ∀ i, P.bar.X.𝒪.RegOn V (g i)} {f : P.bar.X.Raw}
    {rf : P.bar.X.𝒪.RegOn (leftOpen P) f}
    {P q t c p y b N}
    (E : Entries P q t c p y b N j s h v L F z g rg rf)

def Entries.pair : I ⊕ G → CechPair P (leftOpen P) V :=
  Sum.elim E.source (fun i => nodePair P (rg i) (leftOpen P))
def Entries.get (i : I ⊕ G) : Entry P q t c p y b N (E.pair i) L s h v :=
  match i with
  | .inl x => E.normal x
  | .inr x => E.deleted x

def Entries.vectors (i : I ⊕ G) : Fin k → R := (E.get i).vector

theorem Entries.global {i : I ⊕ G} (hi : i ∈ (Sum.inl '' F)) :
    FromGlobal (E.get i).form.patch.realizedN := by
  obtain ⟨a,ha,rfl⟩ := hi
  exact E.hol a ha

open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {A : Cell (SchFT H.A)}
    {φ₀ : H.A →+* K} {a : Cell.Along (Cell.pair j) A (Sp.map φ₀)}
    {m : Marking H n A 1} {Q : Panel 2 H n}

theorem Entries.read (u : I → n → K)
    (hu : ∀ i, ReadsTarget a m Q (z i) (u i)) (i : I ⊕ G) :
    ReadsTarget a m Q (pairForm j 1 (onOpen P (E.pair i).left) 0)
      (Sum.elim u (fun _ => 0) i) := by
  cases i with
  | inl x =>
    change ReadsTarget a m Q (pairForm j 1 (onOpen P (E.source x).left) 0) (u x)
    rw [E.point]
    exact hu x
  | inr x =>
    change ReadsTarget a m Q (pairForm j 1 (onOpen P (nodePair P (rg x) (leftOpen P)).left) 0) 0
    rw [node_target]
    exact reads_zero _ _ _

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.entries_exist
#print axioms JSP1045.Prym.Graph.Entries.pair
#print axioms JSP1045.Prym.Graph.Entries.get
#print axioms JSP1045.Prym.Graph.Entries.vectors
#print axioms JSP1045.Prym.Graph.Entries.global
#print axioms JSP1045.Prym.Graph.Entries.read
end


set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 265000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence Geo Cell LogFam
variable {K R : Type} [Field K] [CommRing R] (P : SNC K)
    {L : P.bar.X.Line} {V : Opens P.bar.X}
    {s h : P.bar.X.Raw} {ι : Type} [Fintype ι] {v : ι → P.bar.X.Raw}
    {X Y : SchFT R} {φ : K →+* R}
    (q : SFT.Cart (Sp.map φ) X P.bar)
    (t : R) (c : ι → R) (p : Y ⟶ X) (y : Y.X.Raw)

variable [IsNoetherianRing R] [CharZero K] [Smooth X.π] [Smooth Y.π]
    [IsAffine P.U.X] [LogSch.DivisorFacts] [Mixed] [LogFam.EvalFacts]




open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients

variable {J : Hall} {k : ℕ} {Z : SchFT J.A} {δ : Z ⟶ Z} {B : Coeff J (Fin k)}
    {τ : J.A →+* R} (b : SFT.Cart (Sp.map τ) Y Z)
    (N : AntiMarking Z δ B.toArithmeticSystem)


variable
    (r : RootUniversal (q.hom.lineMap L)
      (movingDisc (X := X) (P := P) t c q.hom s h v) p.hom y)
    (dim : ∀ x, P.U.π.rdim x = 1)
    (rs : L.Reg s) (rh : (L^2).Reg h) (rv : ∀ i, (L^2).Reg (v i))
    (bd : ∀ x, x ∉ Set.range P.j.hom → ¬ IsUnit (s x))
    (cover : (leftOpen P) ⊔ V = ⊤) (unit : ∀ x ∈ ((leftOpen P) ⊓ V : Opens P.bar.X), IsUnit (s x))
    (σ : K →+* ℂ)
    (measure : MeasuresAnti b B N)


open PeriodBounds.GeometricFamilies Matrix Module JSP1045.BettiFrame.Family

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {D : SchFT K} [IsAffine D.X] [Etale D.π] [IsProjective D.π]
    (j : D ⟶ P.U) [IsClosedImmersion j.hom]
    {A : Cell (SchFT H.A)} {φ₀ : H.A →+* K}
    {u₁ : Cell.Along (Cell.pair j) A (Sp.map φ₀)}
    {m : Marking H n A 1} {Q : Panel 2 H n}
    {d : Basis n H.A (A.HN 1)}

include r dim rs rh rv in
theorem cover_rdim (z : Y.X) : Y.π.rdim z = 1 := by
  have : IsLocallyNoetherian X.X := LocallyOfFiniteType.isLocallyNoetherian X.π
  have dx (x) : X.π.rdim x = 1 :=
    (Scheme.Hom.rdim_baseChange q.pb x).trans (compact_rdim P dim _)
  have two (x : X.X) : IsUnit (2 : X.X.Os x) := by
    simpa only [← one_add_one_eq_two, map_add, map_one] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : K) ≠ 0)).map
      ((X.π.pt (X.X.ptOs x)).toRingHom.comp φ)
  have rd : ((q.hom.lineMap L)^2).Reg (movingDisc (X := X) (P := P) t c q.hom s h v) := by
    apply Node.reg (rs.pull q.hom)
    · simpa only [map_pow] using rh.pull q.hom
    · exact fun x => (X.π.regAt_spCoord t x).line
    · apply X.π.reg_sum_spCoord
      intro i
      simpa only [map_pow] using (rv i).pull q.hom
  exact (cover_dimension p r rd two z).trans (dx _)

include r dim rs rh rv bd cover unit σ measure in
theorem tabulate (ha : IsAffineOpen (leftOpen P)) (hv : IsAffineOpen V)
    (hw : IsAffineOpen ((leftOpen P) ⊓ V))
    (cart : u₁.IsCart) (compat : Compatible A) (fr : m.DefinesPeriodFrame d Q)
    {G : Type} (g : G → P.bar.X.Raw)
    (rg : ∀ i, P.bar.X.𝒪.RegOn V (g i)) {f : P.bar.X.Raw}
    (rf : P.bar.X.𝒪.RegOn (leftOpen P) f) :
    ∃ (I : Type) (_ : Fintype I) (F : Set I) (z : I → (Cell.pair j).HD 1) (a : I → n → K),
      (∀ i, ReadsTarget u₁ m Q (z i) (a i)) ∧
      (∀ (s : H.Mark) (t : K →+* ℂ), (Sp.map φ₀).pt (Sp.pt t) = H.seat (H.loc s) →
        Submodule.span ℂ (Set.range (fun i => t ∘ a i)) = ⊤ ∧
        (Q.fiber s).F 1 =
          Submodule.span ℂ ((fun i => (Q.P s).val *ᵥ (t ∘ a i)) '' F)) ∧
      Nonempty (Entries P q t c p y b N j s h v L F z g rg rf) := by
  have sm : ∀ i, Smooth ((Cell.pair j).X i).π := by
    rintro (i|i)
    · exact inferInstanceAs (Smooth D.π)
    · exact inferInstanceAs (Smooth P.U.π)
  obtain ⟨I,fi,F,z,a,w,hz,spans⟩ := target_list cart compat fr σ sm
  exact ⟨I,fi,F,z,a,w,spans,entries_exist P q t c p y b N r dim rs rh rv bd cover unit σ
    measure ha hv hw j F z hz g rg rf⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.cover_rdim
#print axioms JSP1045.Prym.Graph.tabulate


