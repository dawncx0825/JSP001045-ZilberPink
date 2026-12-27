import JSP1045.ChartImage

/-! A single copy of a marked affine system as an arithmetic input.
There are no auxiliary affine factors. Coordinates that vanish on
the prescribed subscheme supply integer equations of degree one. -/
noncomputable section
namespace JSP1045.HallTile
open Set OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

open OAI.AlgebraicGeometry.ZilberPink.Period
abbrev one (i : FI) := FI.of (Fin 1 × i)
abbrev nil := FI.of Empty
variable {i : FI} (X : AffineSystem (one i))

def T : Tile where
  I := i
  M := {y | (fun p => y p.2) ∈ X.base}
  special := fun _ _ => False

lemma base : X.base = (T X).base 1 := by
  ext y
  have e (k : Fin 1) : (fun p : Fin 1 × i => y (k,p.2)) = y := by
    funext p
    exact congrArg y (Prod.ext (Subsingleton.elim _ _) rfl)
  change y ∈ X.base ↔ ∀ k : Fin 1, (fun p => y (k,p.2)) ∈ X.base
  simp only [e, implies_true, forall_const]

abbrev Ambient := (T X).Ext 1 nil

def emb (s : X.H.Pt) : Ambient X := Sum.elim (X.coords s) Empty.elim

lemma fst_emb (s : X.H.Pt) : (T X).fst (emb X s) = X.coords s := rfl

lemma qm : QMorph (emb X) := by
  apply QMorph.pi
  rintro (k | k)
  · exact qmorph_hall X.H (X.coord k)
  · exact k.elim

lemma ci (g : X.Good) : ClosedImm (emb X) := by
  exact ClosedImm.of_comp (T X).qmorph_fst.morph (qm X).morph
    (hall_coord_imm X.H X.coord g.adjoin)

lemma space : (T X).space 1 nil = range (emb X) := by
  ext x
  change (T X).fst x ∈ (T X).base 1 ↔ _
  rw [← base]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,?_⟩
    funext k
    rcases k with k|k
    · exact congrFun h k
    · exact k.elim
  · rintro ⟨s,rfl⟩
    exact ⟨s,rfl⟩

def vanishing (L : Set i) := {s : X.H.Pt | ∀ k ∈ L, X.coords s (0,k) = 0}

lemma equations (L : Set i) : (T X).IntInput 1 (emb X '' vanishing X L) := by
  let v (k : i) : (T X).iext 1 nil := Sum.inl (0,k)
  refine ⟨(fun k => MvPolynomial.X (v k)) '' L,?_,?_⟩
  · rintro _ ⟨k,_,rfl⟩
    refine ⟨by simp,fun d => ?_⟩
    rw [MvPolynomial.coeff_X']
    split <;> simp
  rw [space]
  ext z
  constructor
  · rintro ⟨s,hs,rfl⟩
    refine ⟨⟨s,rfl⟩,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    rw [MvPolynomial.aeval_X]
    exact hs k hk
  · rintro ⟨⟨s,rfl⟩,h⟩
    refine ⟨s,fun k hk => ?_,rfl⟩
    have a := h _ (mem_image_of_mem _ hk)
    rw [MvPolynomial.aeval_X] at a
    exact a

end JSP1045.HallTile
