import JSP1045.PrymDivTwisted
import JSP1045.PrymDivPatchRatio
import JSP1045.PrymDivPatch

/-! Stalkwise compatibility of the corrected differentials with
the primitive on the overlap. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function
open OAI.NumberTheory.Transcendence LogSch LogFam
variable {K : Type} [Field K] {P : SNC K} {L : P.bar.X.Line}
    {Y : SchFT K} [Smooth Y.π]
    {s h t v : P.bar.X.Raw} {y : Y.X.Raw} (p : Y ⟶ P.bar)

theorem root_mono {d : P.bar.X.Raw} (r : RootUniversal L d p.hom y)
    (rd : (L^2).Reg d) (two : ∀ x, IsUnit (2 : P.bar.X.Os x)) (z : Y.X) :
    Injective (fun m : omega Y z => y z • m) := by
  apply scalar_mono (Y.π.smoothAt z)
  by_cases hy : IsUnit (y z)
  · exact isRegular_iff_mem_nonZeroDivisors.mp hy.isRegular
  · have sm : (p.hom ≫ P.bar.π).SmoothAt z := by rw [p.over];exact Y.π.smoothAt z
    have nz := mt (r.toRoot.unit_iff z).mpr hy
    have c := r.simple_branch rd (P.bar.π.smoothAt _) sm (two _) nz
    exact (r.ramified rd nz c).1.mem_nonZeroDivisors ()

def primitive (p : Y ⟶ P.bar) (s : P.bar.X.Raw) (y : Y.X.Raw) (f : P.bar.X.Raw) :
    Y.X.Raw :=
  rootRatio p.hom s y * p.hom.rawMap f + rootRatio p.hom s y * p.hom.rawMap f

theorem primitive_regular (rs : L.Reg s) (ry : (p.hom.lineMap L).Reg y)
    {z : Y.X} (u : IsUnit (s (p.hom z))) {f : P.bar.X.Raw}
    (hf : P.bar.X.𝒪.RegAt (p.hom z) f) :
    Y.X.𝒪.RegAt z (primitive p s y f) := by
  have a := (root_regular rs ry u).mul (p.hom.map𝒪.regAt (x := z) hf)
  exact a.add a

variable [DivisorFacts]
set_option backward.isDefEq.respectTransparency.types false in
theorem patch_lift (r : RootUniversal L (Node.disc s h t v) p.hom y)
    (rd : (L^2).Reg (Node.disc s h t v)) (two : ∀ x, IsUnit (2 : P.bar.X.Os x))
    (rs : L.Reg s) (bd : ∀ x, x ∉ Set.range P.j.hom → ¬ IsUnit (s x))
    {z : Y.X} (u : IsUnit (s (p.hom z)))
    (f : P.bar.X.Raw) (ht : (P.family.diff.stalk (p.hom z)).dx (t (p.hom z)) = 0)
    (x₁ x₂ a₁ a₂ b₁ b₂ : (logOmega P).Raw)
    (hx : ∀ x, x = p.hom z → x₁ x - x₂ x =
      (P.family.diff.stalk x).dx (f x) + (P.family.diff.stalk x).dx (f x))
    (ha : ∀ x, x = p.hom z → a₁ x - a₂ x =
      correction (P.family.diff.stalk x) (f x) (ratio s h x))
    (hb : ∀ x, x = p.hom z → b₁ x - b₂ x =
      correction (P.family.diff.stalk x) (f x) (ratio s v x))
    (c₁ c₂ : (omega P.bar).Raw)
    (hc₁ : ∀ x, poleMap P x (c₁ x) = s x • ((x₁ - t • a₁ - t^2 • b₁) x))
    (hc₂ : ∀ x, poleMap P x (c₂ x) = s x • ((x₂ - t • a₂ - t^2 • b₂) x))
    (m n : (omega Y).Raw)
    (hm : y • m = (differential p).rawMap c₁)
    (hn : y • n = (differential p).rawMap c₂) :
    m z - n z = ((od Y).stalk z).dx (primitive p s y f z) := by
  have e := root_ratio_eq r.toRoot u
  have j := LogFam.Map.allows P.logForget (p.hom z)
  have q := LogFam.Map.allows ((LogFam.ofSFT (Sp K)).map p) z
  have inj := (pole_clear P (p.hom z) _ (boundary_order P rs bd (p.hom z))).1
  exact patch_log q j (Scheme.Hom.id_mapOs _) inj _ _ _ _ _ _ _
    ht e.1 e.2 _ _ _ _ _ _ (hx _ rfl) (ha _ rfl) (hb _ rfl)
    _ _ (hc₁ _) (hc₂ _) _ _ (congrFun hm z) (congrFun hn z) (root_mono p r rd two z)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.primitive_regular
#print axioms JSP1045.Prym.Graph.patch_lift
