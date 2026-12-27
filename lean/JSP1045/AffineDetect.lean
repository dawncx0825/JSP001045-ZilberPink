import JSP1045.PieceIntegral
import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareForms

/-! On a smooth affine pair, degree-one comparison can be detected by
rational tests that evaluate every de Rham class by elementary path integrals. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Matrix Module Set Opposite
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic Cx

variable {K : Type} [Field K] {X D : SchFT K} [Smooth X.π] [Smooth D.π]
    [IsAffine X.X] [IsAffine D.X] (f : D ⟶ X) (s : K →+* ℂ)

local notation "Ω" => NΓ K
include s in
theorem affine_pair_form [DRComparison] {i : ℤ} (v : (pair f).HD i) :
    ∃ (a : ((Ω).obj (op X)).E i) (b : ((Ω).obj (op D)).E (i-1)),
      PairFormCycle f a b ∧ v = pairForm f i a b := by
  obtain ⟨t,rfl⟩ := ((pair f).fromForms_bijective s (by
    rintro (_ | _)
    · exact ‹Smooth D.π›
    · exact ‹Smooth X.π›) (by
    rintro (_ | _)
    · exact ‹IsAffine D.X›
    · exact ‹IsAffine X.X›) i).2 v
  obtain ⟨c,hc,e⟩ := cl_surj ((cohPairIso Ω f).hom.H i t)
  refine ⟨fiber.fst c,fiber.snd c,(fiber.cycle_iff _).mp hc,?_⟩
  rw [pairForm,fiber.mk_eta,e,iso_hom_inv_H_apply]

omit [IsAffine X.X] [IsAffine D.X] [Smooth X.π] [Smooth D.π] in
def pathTest {x y : D.pt (Sp.pt s)} (p : Path (f.an (Sp.pt s) x) (f.an (Sp.pt s) y)) :
    Module.Dual ℂ ((pair f).HB (Sp.pt s) ℂ 1) where
  toFun c := relValue (f.an (Sp.pt s)) p (pairB (Sp.pt s) ℂ 1 f c)
  map_add' _ _ := by rw [map_add,map_add]
  map_smul' _ _ := by rw [map_smul,relValue_smul]; rfl

omit [IsAffine X.X] [IsAffine D.X] [Smooth X.π] [Smooth D.π] in
lemma pathTest_rat {x y : D.pt (Sp.pt s)}
    (p : Path (f.an (Sp.pt s) x) (f.an (Sp.pt s) y))
    (v : (pair f).HB (Sp.pt s) ℚ 1) :
    ∃ r : ℚ, pathTest f s p ((pair f).castB (Sp.pt s) 1 ℚ ℂ v) = r := by
  refine ⟨relValue (f.an (Sp.pt s)) p (pairB (Sp.pt s) ℚ 1 f v), ?_⟩
  change relValue _ p (pairB (Sp.pt s) ℂ 1 f _) = _
  rw [show pairB (Sp.pt s) ℂ 1 f ((pair f).castB (Sp.pt s) 1 ℚ ℂ v) =
    (relPost (f.an (Sp.pt s)) (algebraMap ℚ ℂ).toAddMonoidHom).H 1 (pairB (Sp.pt s) ℚ 1 f v)
    from pairS_postS (SFT.anFunctor (Sp.pt s)) ℚ f (algebraMap ℚ ℂ).toAddMonoidHom v,
    relValue_post]
  rfl

set_option maxHeartbeats 500000 in
theorem affine_detect [Geo.Comparison] [PathConnectedSpace (X.pt (Sp.pt s))]
    (x : D.pt (Sp.pt s)) (v : (pair f).HB (Sp.pt s) ℂ 1) (hv : v ≠ 0) :
    ∃ (y : D.pt (Sp.pt s)) (L : List (ℝ → X.pt (Sp.pt s)))
      (T : Module.Dual ℂ ((pair f).HB (Sp.pt s) ℂ 1)),
      (∀ r ∈ L, SA univ r ∧ SmoothOn r (Icc 0 1)) ∧ T v ≠ 0 ∧
      (∀ b : (pair f).HB (Sp.pt s) ℚ 1, ∃ r : ℚ, T ((pair f).castB (Sp.pt s) 1 ℚ ℂ b) = r) ∧
      ∀ u : (pair f).HD 1,
        ∃ (a : ((Ω).obj (op X)).E 1) (b : ((Ω).obj (op D)).E (1-1)),
        PairFormCycle f a b ∧ u = pairForm f 1 a b ∧
        T ((pair f).period s 1 u) =
          (∫ t in (0:ℝ)..1, velocity (asForm s a) L t) +
          ((asForm s b).value x - (asForm s b).value y) := by
  obtain ⟨y,p,hp,hv⟩ := fixed_detect f x v hv
  obtain ⟨L,hL,wL⟩ := hp.relative
  refine ⟨y,L,pathTest f s p,hL,hv,pathTest_rat f s p,fun u => ?_⟩
  obtain ⟨a,b,h,rfl⟩ := affine_pair_form f s u
  refine ⟨a,b,h,rfl,?_⟩
  rw [← add_sub_assoc]
  exact wL (asForm_closed s h.1) (h.pull_asForm s) (relRestrictSmooth_period_pairForm s h)

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.affine_detect
