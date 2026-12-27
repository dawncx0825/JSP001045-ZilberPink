import JSP1045.PrymDivPatchFamily
import JSP1045.PrymDivClass

/-! The repaired Čech representative on a smooth fiber. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence LogSch LogFam Geo

theorem low_curve {K : Type} [CommRing K] {Y : SchFT K} [Smooth Y.π]
    (dim : ∀ z, Y.π.rdim z = 1) (z : Y.X) :
    Subsingleton (((od Y).stalk z).cdga.Piece 2) := by
  have lo : (Y.π.rdim z : ℤ) < 2 := by rw [dim];decide
  exact ((LogFam.ofSFT (Sp K)).obj Y).piece_subsingleton_of_strict
    (unitsMap_strict Y.π z) (Y.π.smoothAt z) lo

variable {K : Type} [Field K] {P : SNC K} {L : P.bar.X.Line}
    {U V : Opens P.bar.X} {s h t v : P.bar.X.Raw}

variable [DivisorFacts] {Y : SchFT K} [Smooth Y.π] {y : Y.X.Raw}

theorem CechPair.lift_patch (w : CechPair P U V)
    (A : Repair w (ratio s h)) (B : Repair w (ratio s v))
    (cover : U ⊔ V = ⊤) (dy : ∀ z, Y.π.rdim z = 1) (p : Y ⟶ P.bar) (r : RootUniversal L (Node.disc s h t v) p.hom y)
    (two : ∀ x, IsUnit (2 : P.bar.X.Os x)) (dim : ∀ x, P.bar.π.rdim x = 1)
    (rs : L.Reg s) (rh : (L^2).Reg h) (rv : (L^2).Reg v)
    (rt : ∀ x, P.bar.X.𝒪.RegAt x t)
    (ht : ∀ x, (P.family.diff.stalk x).dx (t x) = 0)
    (bd : ∀ x, x ∉ Set.range P.j.hom → ¬ IsUnit (s x))
    (unit : ∀ x ∈ (U ⊓ V : Opens P.bar.X), IsUnit (s x)) :
    ∃ (c d : (omega P.bar).Raw) (m n : (omega Y).Raw),
      (∀ x, poleMap P x (c x) = s x • ((w.l - t • A.l - t^2 • B.l) x)) ∧
      (∀ x, poleMap P x (d x) = s x • ((w.r - t • A.r - t^2 • B.r) x)) ∧
      y • m = (differential p).rawMap c ∧ y • n = (differential p).rawMap d ∧
      Nonempty (Patched (od Y) (p.hom ⁻¹ᵁ U) (p.hom ⁻¹ᵁ V) m n (primitive p s y w.f)) := by
  obtain ⟨c,d,m,n,e1,e2,e3,e4,hm,hn,hg,hglue⟩ :=
    w.lift A B p r two dim rs rh rv rt ht bd unit
  have hc : (p.hom ⁻¹ᵁ U) ⊔ (p.hom ⁻¹ᵁ V) = ⊤ := by
    change p.hom ⁻¹ᵁ (U ⊔ V) = ⊤
    rw [cover]
    rfl
  exact ⟨c,d,m,n,e1,e2,e3,e4,patched hc (low_curve dy) hm hn hg hglue⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.CechPair.lift_patch
