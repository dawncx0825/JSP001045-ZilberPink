import JSP1045.PrymDivWritten
import JSP1045.PrymDivClassFlag

/-! For an F¹ column, the two numerators agree and their transition
vanishes. Choose the Čech representative of the resulting global
regular differential, even before specializing the parameters. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence Geo Cell

variable {K R : Type} [Field K] [CommRing R] {P : SNC K}
    {L : P.bar.X.Line} {U V : Opens P.bar.X}
    {s h : P.bar.X.Raw} {ι : Type} [Fintype ι] {v : ι → P.bar.X.Raw}
    {w : CechPair P U V} {X Y : SchFT R} {φ : K →+* R}
    (q : SFT.Cart (Sp.map φ) X P.bar)
    (t : R) (c : ι → R) (p : Y ⟶ X) (y : Y.X.Raw)

lemma reglued [Smooth Y.π] {A B : Opens Y.X} {m n : (omega Y).Raw} {g : Y.X.Raw}
    (a : Patched (od Y) A B m n g) (same : m = n) (zero : g = 0)
    (cover : A ⊔ B = ⊤) (dim : ∀ z, Y.π.rdim z = 1) :
    ∃ b : Patched (od Y) A B m n g, FromGlobal b.realizedN := by
  subst n g
  have reg (z : Y.X) : (omega Y).RegAt z m := by
    have e : z ∈ A ⊔ B := by rw [cover]; trivial
    rcases (show z ∈ A ∨ z ∈ B from e) with k|k
    · exact a.l.regular k
    · exact a.r.regular k
  exact ⟨_,globalPatched_class _ A B reg (low_curve dim)⟩

variable [IsNoetherianRing R] [CharZero K] [Smooth X.π] [Smooth Y.π]

theorem write_flag [LogSch.DivisorFacts]
    (r : RootUniversal (q.hom.lineMap L)
      (movingDisc (X := X) (P := P) t c q.hom s h v) p.hom y)
    (dim : ∀ x, P.U.π.rdim x = 1)
    (rs : L.Reg s) (rh : (L^2).Reg h) (rv : ∀ i, (L^2).Reg (v i))
    (bd : ∀ x, x ∉ Set.range P.j.hom → ¬ IsUnit (s x))
    (cover : U ⊔ V = ⊤) (unit : ∀ x ∈ (U ⊓ V : Opens P.bar.X), IsUnit (s x))
    {l : (logOmega P).Raw} (reg : ∀ x, (logOmega P).RegAt x l) :
    ∃ (E : Repaired (logPair U V reg) L s h v) (a : Written q t c p y E),
      FromGlobal a.patch.realizedN := by
  obtain ⟨E,ed,el,er,eb⟩ := prepared_log rs bd U V h v reg
  obtain ⟨a⟩ := write_class q t c p y E r dim rs rh rv cover unit
  have : IsLocallyNoetherian X.X := LocallyOfFiniteType.isLocallyNoetherian X.π
  have dx (x) : X.π.rdim x = 1 :=
    (Scheme.Hom.rdim_baseChange q.pb x).trans (compact_rdim P dim _)
  have two (x : X.X) : IsUnit (2 : X.X.Os x) := by
    simpa only [← one_add_one_eq_two, map_add, map_one] using
      (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : K) ≠ 0)).map
        ((X.π.pt (X.X.ptOs x)).toRingHom.comp φ)
  have rd : ((q.hom.lineMap L)^2).Reg (movingDisc (X := X) (P := P) t c q.hom s h v) := by
    apply Node.reg (rs.pull q.hom)
    · simpa only [map_pow] using rh.pull q.hom
    · exact fun x => (X.π.regAt_spCoord t x).line
    · apply X.π.reg_sum_spCoord
      intro i
      simpa only [map_pow] using (rv i).pull q.hom
  have dy (z) : Y.π.rdim z = 1 := (cover_dimension p r rd two z).trans (dx _)
  have f : (fun i => (E.b i).l) = fun i => (E.b i).r :=
    funext fun i => (eb i).1.trans (eb i).2.symm
  have eq : y • a.left = y • a.right := by
    rw [a.eq_left,a.eq_right,ed,el,er,f]
  have same : a.left = a.right := funext fun z =>
    root_cancel p r rd two z (congrFun eq z)
  have zero : overlap p (q.hom.rawMap s) y (q.hom.rawMap (logPair U V reg).f) = 0 := by
    simp [overlap,logPair]
  have all : (p.hom ⁻¹ᵁ (q.hom ⁻¹ᵁ U)) ⊔ (p.hom ⁻¹ᵁ (q.hom ⁻¹ᵁ V)) = ⊤ := by
    change p.hom ⁻¹ᵁ (q.hom ⁻¹ᵁ (U ⊔ V)) = ⊤
    rw [cover]
    rfl
  obtain ⟨b,hb⟩ := reglued a.patch same zero all dy
  exact ⟨E,⟨a.left,a.right,a.eq_left,a.eq_right,b⟩,hb⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.write_flag



