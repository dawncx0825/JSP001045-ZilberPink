import JSP1045.PrymDivFamilyClass
import JSP1045.PrymDivTwinLin

/-! The de Rham class on the total smooth family. No field
assumption on the parameter ring is needed for this step. -/
noncomputable section
set_option maxHeartbeats 205000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence LogSch LogFam Geo
variable {K : Type} [CommRing K] {X Y : SchFT K} {L : X.X.Line}
    {U V : Opens X.X} {s f a h t v : X.X.Raw} {y : Y.X.Raw}

def overlap (p : Y ⟶ X) (s : X.X.Raw) (y : Y.X.Raw) (f : X.X.Raw) : Y.X.Raw :=
  rootRatio p.hom s y * p.hom.rawMap f + rootRatio p.hom s y * p.hom.rawMap f

variable [IsLocallyNoetherian X.X] [Smooth X.π] [Smooth Y.π] (p : Y ⟶ X)

lemma root_cancel {d : X.X.Raw} (r : RootUniversal L d p.hom y)
    (rd : (L^2).Reg d) (two : ∀ x, IsUnit (2 : X.X.Os x)) (z : Y.X) :
    Injective (fun m : omega Y z => y z • m) := by
  apply scalar_mono (Y.π.smoothAt z)
  by_cases hy : IsUnit (y z)
  · exact isRegular_iff_mem_nonZeroDivisors.mp hy.isRegular
  · have sm : (p.hom ≫ X.π).SmoothAt z := by rw [p.over];exact Y.π.smoothAt z
    have nz := mt (r.toRoot.unit_iff z).mpr hy
    have c := r.simple_branch rd (X.π.smoothAt _) sm (two _) nz
    exact (r.ramified rd nz c).1.mem_nonZeroDivisors ()

lemma lift_overlap {A B : Type} [CommRing A] [CommRing B]
    {P : Prelog A} {Q : Prelog B} {D : Diff P} {E : Diff Q}
    {φ : A →+* B} {ψ : P.Hom Q φ} (e : D.Allows E ψ)
    (s f a : A) (l r : D.Omega) (u v : E.Omega) (c y : B)
    (h : l - r = s • correction D f a) (hc : φ a = c^2)
    (hy : y = φ s * c) (hu : y • u = e.omegaMap l) (hv : y • v = e.omegaMap r)
    (mono : Injective (fun m : E.Omega => y • m)) :
    u - v = E.dx (c * φ f + c * φ f) := by
  apply mono
  change y • (u - v) = y • _
  rw [smul_sub,hu,hv,← map_sub,h,map_smulₛₗ,correction_pull,hc,correction_square,hy,mul_smul]

lemma Twin.overlap (D : Twin X L U V s f a)
    (r : RootUniversal L (Node.disc s h t v) p.hom y)
    (rd : (L^2).Reg (Node.disc s h t v)) (two : ∀ x, IsUnit (2 : X.X.Os x))
    (m n : (omega Y).Raw) (hm : y • m = (differential p).rawMap D.l)
    (hn : y • n = (differential p).rawMap D.r)
    {z : Y.X} (hz : p.hom z ∈ (U ⊓ V : Opens X.X)) (hs : IsUnit (s (p.hom z)))
    (ha : a (p.hom z) = 1 - t (p.hom z) * ratio s h (p.hom z) -
      t (p.hom z)^2 * ratio s v (p.hom z)) :
    m z - n z = ((od Y).stalk z).dx (Graph.overlap p s y f z) := by
  let E := LogFam.Map.allows ((LogFam.ofSFT (Sp K)).map p) z
  obtain ⟨hr,hy⟩ := root_ratio_eq r.toRoot hs
  rw [← ha] at hr
  exact lift_overlap E (s (p.hom z)) (f (p.hom z)) (a (p.hom z))
    (D.l (p.hom z)) (D.r (p.hom z)) (m z) (n z) (rootRatio p.hom s y z) (y z)
    (D.sub _ hz) hr hy (congrFun hm z) (congrFun hn z) (root_cancel p r rd two z)

theorem Twin.patch (D : Twin X L U V s f a)
    (r : RootUniversal L (Node.disc s h t v) p.hom y)
    (rd : (L^2).Reg (Node.disc s h t v)) (two : ∀ x, IsUnit (2 : X.X.Os x))
    (dx : ∀ x, X.π.rdim x = 1) (dy : ∀ z, Y.π.rdim z = 1)
    (rs : L.Reg s) (cover : U ⊔ V = ⊤) (reg : X.X.𝒪.RegOn (U ⊓ V : Opens X.X) f)
    (hs : ∀ x ∈ (U ⊓ V : Opens X.X), IsUnit (s x))
    (ha : ∀ x ∈ (U ⊓ V : Opens X.X),
      a x = 1 - t x * ratio s h x - t x^2 * ratio s v x) :
    ∃ (m n : (omega Y).Raw), y • m = (differential p).rawMap D.l ∧
      y • n = (differential p).rawMap D.r ∧
      Nonempty (Patched (od Y) (p.hom ⁻¹ᵁ U) (p.hom ⁻¹ᵁ V) m n (Graph.overlap p s y f)) := by
  obtain ⟨m,hm,rm⟩ := lift_differential p r rd two dx D.l
  obtain ⟨n,hn,rn⟩ := lift_differential p r rd two dx D.r
  have hc : (p.hom ⁻¹ᵁ U) ⊔ (p.hom ⁻¹ᵁ V) = ⊤ := by
    change p.hom ⁻¹ᵁ (U ⊔ V) = ⊤
    rw [cover]
    rfl
  refine ⟨m,n,hm,hn,patched hc (low_curve dy) (fun {x} e => rm x (D.left e))
    (fun {x} e => rn x (D.right e)) ?_ ?_⟩
  · intro z hz
    have g := (root_regular rs r.reg (hs _ hz)).mul (p.hom.map𝒪.regAt (x := z) (reg hz))
    exact g.add g
  · intro z hz
    exact D.overlap p r rd two m n hm hn hz (hs _ hz) (ha _ hz)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Twin.patch
