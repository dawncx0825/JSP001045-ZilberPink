import JSP1045.PrymDivCurve
import JSP1045.PrymDivPatchLift
import JSP1045.PrymDivRingSplit

/-! Extending a logarithmic Čech representative across a smoothing.
The two correction terms are chosen once, independently of time.
Specializing the lifted forms recovers the original forms on the
positive sheet, and their negatives on the other sheet. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence LogSch LogFam Geo
variable {K : Type} [Field K] {P : SNC K} {L : P.bar.X.Line}
    {U V : Opens P.bar.X} {s h t v : P.bar.X.Raw}

structure CechPair (P : SNC K) (U V : Opens P.bar.X) where
  l : (logOmega P).Raw
  r : (logOmega P).Raw
  f : P.bar.X.Raw
  left : (logOmega P).RegOn U l
  right : (logOmega P).RegOn V r
  reg : P.bar.X.𝒪.RegOn (U ⊓ V : Opens P.bar.X) f
  glued : ∀ x ∈ (U ⊓ V : Opens P.bar.X), l x - r x =
    (P.family.diff.stalk x).dx (f x) + (P.family.diff.stalk x).dx (f x)

structure Repair (w : CechPair P U V) (a : P.bar.X.Raw) where
  l : (logOmega P).Raw
  r : (logOmega P).Raw
  left : (logOmega P).RegOn U l
  right : (logOmega P).RegOn V r
  delta : ∀ x ∈ (U ⊓ V : Opens P.bar.X),
    l x - r x = correction (P.family.diff.stalk x) (w.f x) (a x)

theorem CechPair.repair [HodgeComparison] [DivisorFacts] [IsAffine P.U.X]
    (w : CechPair P U V) (σ : K →+* ℂ) (dim : ∀ x, P.U.π.rdim x = 1)
    (cover : U ⊔ V = ⊤) (rs : L.Reg s) (rh : (L^2).Reg h)
    (unit : ∀ x ∈ (U ⊓ V : Opens P.bar.X), IsUnit (s x)) :
    Nonempty (Repair w (ratio s h)) := by
  have lo (x) : P.U.π.rdim x < (2 : ℤ) := by rw [dim];decide
  obtain ⟨a,b,ra,rb,e⟩ := solve P σ lo (compact_rdim P dim) cover w.reg
    (a := ratio s h) (fun x hx => ratio_regular rs rh (unit x hx))
  exact ⟨⟨a,b,ra,rb,e⟩⟩

variable [DivisorFacts] {Y : SchFT K} [Smooth Y.π] {y : Y.X.Raw}

theorem CechPair.lift (w : CechPair P U V)
    (A : Repair w (ratio s h)) (B : Repair w (ratio s v))
    (p : Y ⟶ P.bar) (r : RootUniversal L (Node.disc s h t v) p.hom y)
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
      (omega Y).RegOn (p.hom ⁻¹' U) m ∧ (omega Y).RegOn (p.hom ⁻¹' V) n ∧
      Y.X.𝒪.RegOn (p.hom ⁻¹' ↑(U ⊓ V : Opens P.bar.X)) (primitive p s y w.f) ∧
      ∀ z, p.hom z ∈ (U ⊓ V : Opens P.bar.X) →
        m z - n z = ((od Y).stalk z).dx (primitive p s y w.f z) := by
  have rd := Node.reg rs rh (t := t) rt rv
  obtain ⟨c,m,hc,hm,rm⟩ := log_lift P p r rd two dim rs bd (w.l - t • A.l - t^2 • B.l)
  obtain ⟨d,n,hd,hn,rn⟩ := log_lift P p r rd two dim rs bd (w.r - t • A.r - t^2 • B.r)
  refine ⟨c,d,m,n,hc,hd,hm,hn,?_,?_,?_,?_⟩
  · intro z hz
    apply rm
    rw [pow_two]
    exact ((w.left hz).sub ((rt _).smul (A.left hz))).sub
      (((rt _).mul (rt _)).smul (B.left hz))
  · intro z hz
    apply rn
    rw [pow_two]
    exact ((w.right hz).sub ((rt _).smul (A.right hz))).sub
      (((rt _).mul (rt _)).smul (B.right hz))
  · intro z hz
    exact primitive_regular p rs r.reg (unit _ hz) (w.reg hz)
  · intro z hz
    exact patch_lift p r rd two rs bd (unit _ hz) w.f (ht _) w.l w.r A.l A.r B.l B.r
      (fun _ e => e.symm ▸ w.glued _ hz) (fun _ e => e.symm ▸ A.delta _ hz)
      (fun _ e => e.symm ▸ B.delta _ hz) c d hc hd m n hm hn

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.CechPair.repair
#print axioms JSP1045.Prym.Graph.CechPair.lift
