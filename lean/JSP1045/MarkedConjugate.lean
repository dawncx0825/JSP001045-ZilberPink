import JSP1045.MarkedCoordinates
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Variety

/-! The cartesian comparison at an arbitrary conjugate mark follows from
the geometric presentation on the chosen complex fibre. -/
noncomputable section
namespace JSP1045.BettiFrame.Family
open AlgebraicGeometry CategoryTheory Matrix Module Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {G G' : AGp (Sp ℂ)} (d : G.SemiData) (d' : G'.SemiData)
  (σ : QGal) (c : AGp.Cart (Sp.map σ.toAlgHom.toRingHom) G' G)

theorem section_hom (x : G.ratPt) : (G.asSection x).hom = x.val.hom := by
  have h : G.alg.sectionEquiv.symm (G.asSection x) = G.rawEquiv _ x := by
    rw [sectionEquiv_symm,AGp.asSection_pt,AGp.ratMap_id]
  rw [← show G.alg.sectionEquiv (G.rawEquiv _ x) = G.asSection x from
    (G.alg.sectionEquiv.symm_apply_eq.mp h).symm, sectionEquiv_hom]
  rfl

theorem section_twist (x : Points d) :
    (Cart.base (Sp.map σ.toAlgHom.toRingHom)).Comm c.alg
      (G'.asSection (twistAdd d d' σ c x)) (G.asSection x) := by
  unfold Cart.Comm
  erw [section_hom (G := G') (twistAdd d d' σ c x),section_hom (G := G) x,Cart.base_hom]
  have h := congrArg Scheme.pt.hom (twistAdd_val d d' σ c x)
  rw [Scheme.pt.hom_pt,Scheme.pt.hom_map] at h
  exact h

lemma marker_eval (x : G.ratPt) (i : Option (Fin 1)) :
    (marked d x).u ((marked d x).index i) = (i.elim (0 : ℤ) (fun _ => 1)) • x := by
  cases i with
  | none =>
    change ((0 : ℤ) • x) = (0 : ℤ) • x
    rfl
  | some j =>
    change ((Pi.single j (1 : ℤ) : Fin 1 → ℤ) 0) • x = (1 : ℤ) • x
    rw [show j = (0 : Fin 1) from Subsingleton.elim _ _]; simp

theorem markers_twist (x : Points d) (i : Option (Fin 1)) :
    (Cart.base (Sp.map σ.toAlgHom.toRingHom)).Comm c.alg
      ((marked d' (twistAdd d d' σ c x)).markers i) ((marked d x).markers i) := by
  have h : twistAdd d d' σ c ((marked d x).u ((marked d x).index i)) =
      (marked d' (twistAdd d d' σ c x)).u ((marked d' (twistAdd d d' σ c x)).index i) := by
    erw [marker_eval d x i,marker_eval d' (twistAdd d d' σ c x) i]
    exact map_zsmul (twistAdd d d' σ c) _ _
  have z := section_twist d d' σ c ((marked d x).u ((marked d x).index i))
  rw [h] at z
  exact z

variable {H : Hall} (P : SNC H.A)
    (y : Option (Fin 1) → (base (Sp H.A) ⟶ P.U))

def PresentsAt (s : H.Pt) (x : G.ratPt) : Prop :=
  ∃ a : Cart (Sp.map s.toRingHom) G.alg P.U,
    ∀ i, (Cart.base (Sp.map s.toRingHom)).Comm a ((marked d x).markers i) (y i)

lemma comm_chain {S T U : Scheme.{0}} {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}
    {X : SFT S} {Y : SFT T} {Z : SFT U} {a : Cart u X Y} {b : Cart v Y Z}
    {f : base S ⟶ X} {g : base T ⟶ Y} {j : base U ⟶ Z}
    (eq : u ≫ v = w) (hf : (Cart.base u).Comm a f g) (hg : (Cart.base v).Comm b g j) :
    (Cart.base w).Comm ((a.comp b).cast eq) f j := by
  subst w
  exact hf.trans hg

set_option maxHeartbeats 420000 in
theorem conjugate_present {s : H.Pt} {x : Points d} (h : PresentsAt d P y s x) :
    PresentsAt d' P y (qconj σ s) (twistAdd d d' σ c x) := by
  obtain ⟨a,ha⟩ := h
  have eq : Sp.map σ.toAlgHom.toRingHom ≫ Sp.map s.toRingHom =
      Sp.map (qconj σ s).toRingHom := by
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext fun t => (qconj_hall H σ s t).symm)
  refine ⟨(c.alg.comp a).cast eq,fun i => ?_⟩
  exact comm_chain eq (markers_twist d d' σ c x i) (ha i)

end JSP1045.BettiFrame.Family
