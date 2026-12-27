import JSP1045.PrymDivWritten
import JSP1045.PrymDivWindowOpen

/-! Descent of the pencil to a coefficient field, retaining the actual
factorizations on schemes for subsequent analytic evaluation. -/
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory SFT TopologicalSpace Set Function
open OAI.NumberTheory.Transcendence

variable {A B C : Type} [CommRing A] [CommRing B] [Field C]
    {X : SchFT A} {Y : SchFT B} {Z : SchFT C}
    {f : A →+* B} {g : B →+* C}

theorem factor_cart {T : Type} [CommRing T] {W : SchFT T} {d : T →+* B}
    (a : Cart (Sp.map f) Y X) (b : Cart (Sp.map d) Y W)
    (c : Cart (Sp.map (g.comp f)) Z X)
    {L : X.X.Line} {s : X.X.Raw} {M : W.X.Line} {w : W.X.Raw}
    (line : a.hom.lineMap L = b.hom.lineMap M)
    (section_eq : a.hom.rawMap s = b.hom.rawMap w) :
    ∃ (u : Cart (Sp.map g) Z Y) (p : Cart (Sp.map (g.comp d)) Z W),
      c.hom = u.hom ≫ a.hom ∧ p.hom = u.hom ≫ b.hom ∧
      c.hom.lineMap L = p.hom.lineMap M ∧ c.hom.rawMap s = p.hom.rawMap w := by
  obtain ⟨u,hu⟩ := cart_factor a c
  have h := u.pb.paste_horiz b.pb
  rw [← Sp.map_comp] at h
  refine ⟨u,⟨_,h⟩,hu.symm,rfl,?_,?_⟩
  · rw [← hu]
    exact (DFunLike.congr_fun (Scheme.Hom.comp_lineMap u.hom a.hom) L).trans
      ((congrArg (u.hom.lineMap) line).trans (DFunLike.congr_fun (Scheme.Hom.comp_lineMap u.hom b.hom).symm M))
  · rw [← hu]
    exact (DFunLike.congr_fun (Scheme.Hom.comp_rawMap u.hom a.hom) s).trans
      ((congrArg (u.hom.rawMap) section_eq).trans (DFunLike.congr_fun (Scheme.Hom.comp_rawMap u.hom b.hom).symm w))

variable {P : SNC C} {J : Type} [CommRing J]
    {Q : SNC J} {ψ : Sp C ⟶ Sp J}
    {L : Q.bar.X.Line} {s h : Q.bar.X.Raw}
    (j : SnPair.Cart ψ P Q)

theorem field_cover [IsAffine P.U.X] (dim : ∀ x, P.U.π.rdim x = 1)
    (tr : Transverse Q.bar.π L s h)
    (bound : ∀ x ∉ range Q.j.hom, ¬ IsUnit (s x)) :
    let s₀ := j.bar.hom.rawMap s
    ∃ (I : P.bar.X.IdealSheafData) (V : Opens P.bar.X),
      SimpleSection P.bar (j.bar.hom.lineMap L) s₀ I ∧
      (∀ x ∉ range P.j.hom, ¬ IsUnit (s₀ x)) ∧
      (∀ x ∈ (leftOpen P ⊓ V : Opens P.bar.X), IsUnit (s₀ x)) ∧
      (range P.j.hom)ᶜ ⊆ V ∧ leftOpen P ⊔ V = ⊤ ∧
      IsAffineOpen (leftOpen P) ∧ IsAffineOpen V ∧ IsAffineOpen (leftOpen P ⊓ V) := by
  obtain ⟨I,hI⟩ := simple_of_transverse (tr.pull j.bar.pb)
  obtain ⟨V,hv,hy,hm⟩ := window P dim hI
  have hu : IsAffineOpen (leftOpen P) := isAffineOpen_opensRange _
  have sep : P.bar.X.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from P.bar.π]
    infer_instance⟩
  refine ⟨I,V,hI,?_,fun x hx => hm x hx.1 hx.2,hy,?_,hu,hv,hu.inf hv⟩
  · intro x hx u
    rw [SnPair.range_pullback j.comm.pb] at hx
    exact bound _ hx ((isUnit_map_iff (j.bar.hom.mapOs _) _).mp u)
  · apply top_unique
    intro x _
    exact or_iff_not_imp_left.mpr (fun n => hy n)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.factor_cart
#print axioms JSP1045.Prym.Graph.field_cover

