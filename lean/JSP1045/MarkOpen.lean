import JSP1045.MarkLocalFrame

/-! Marked sections after a principal restriction of the parameter space. -/
noncomputable section
namespace JSP1045.BettiFrame.Family
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell Geo Function Groups Matrix SFT
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems

section
variable {S T U : Scheme.{0}} {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}
  {X : SFT S} {Y : SFT T} {Z : SFT U}

private lemma factorCart (a : Cart w X Z) (b : Cart v Y Z) (e : u ≫ v = w) :
    ∃ c : Cart u X Y, c.hom ≫ b.hom = a.hom := by
  let p := Y.cart u
  let k := (p.comp b).cast e
  let c := ((Cart.ofIso (a.iso k)).comp p).cast (Category.id_comp u)
  refine ⟨c, ?_⟩
  change ((a.iso k).hom.hom ≫ p.hom) ≫ b.hom = _
  rw [Category.assoc]
  exact a.iso_hom k

theorem factorSections {I : Type}
    {x : I → (base S ⟶ X)} {y : I → (base T ⟶ Y)} {z : I → (base U ⟶ Z)}
    (a : Cart w X Z) (b : Cart v Y Z) (e : u ≫ v = w)
    (hx : ∀ i, (Cart.base w).Comm a (x i) (z i))
    (hy : ∀ i, (Cart.base v).Comm b (y i) (z i)) :
    ∃ c : Cart u X Y, ∀ i, (Cart.base u).Comm c (x i) (y i) := by
  obtain ⟨c,hc⟩ := factorCart a b e
  refine ⟨c,fun i => ?_⟩
  apply b.pb.hom_ext
  · rw [Category.assoc,hc,(hx i).eq,Category.assoc,(hy i).eq]
    simp only [Cart.base_hom,← Category.assoc,e]
  · rw [Category.assoc,c.over,← Category.assoc,(x i).over,Category.assoc,(y i).over]
    simp

end

variable {H J : Hall} {I : Type} [Finite I]
    {P : SNC H.A} {y : I → (base (Sp H.A) ⟶ P.U)}

theorem base_sections (u : Pass J H) (P : SNC H.A) (y : I → (base (Sp H.A) ⟶ P.U)) :
    ∃ (Q : SNC J.A) (z : I → (base (Sp J.A) ⟶ Q.U))
      (a : Cart (Sp.map u.ψ) Q.U P.U),
      (∀ i, (Cart.base _).Comm a (z i) (y i)) ∧
      ∃ f : Along (Q.U.markCell z) (P.U.markCell y) (Sp.map u.ψ), f.IsCart := by
  let p := Sp.map u.ψ
  let a := (P.cart p).U
  let z i := (Cart.base p).liftMap a (y i)
  have h (i) : (Cart.base p).Comm a (z i) (y i) := Cart.comm_liftMap ..
  obtain ⟨b,hb⟩ := markMap_square_cart p a h
  exact ⟨P.baseChange p,z,a,h,Along.pairCart _ _ _ _ hb, Along.isCart_pairCart hb⟩

variable {G : AGp (Sp ℂ)} {d : G.SemiData} {x : G.ratPt}
    {u : Pass J H} {Q : SNC J.A} {t : J.Mark}

theorem Presents.pull {y : Option (Fin 1) → (base (Sp H.A) ⟶ P.U)}
    {z : Option (Fin 1) → (base (Sp J.A) ⟶ Q.U)}
    (h : Presents d P y (u.lift t) x) (a : Cart (Sp.map u.ψ) Q.U P.U)
    (ha : ∀ i, (Cart.base _).Comm a (z i) (y i)) :
    Presents d Q z t x := by
  obtain ⟨b,hb⟩ := h
  have e : Sp.map (J.eval t) ≫ Sp.map u.ψ = Sp.map (H.eval (u.lift t)) := by
    rw [← Sp.map_comp]
    exact congrArg Sp.map (congrArg Sol.toRingHom (u.loc_lift t).symm)
  exact factorSections b a e hb ha

theorem marked_open [Mixed] [LogFam.EvalFacts] (P : SNC H.A)
    (y : I → (base (Sp H.A) ⟶ P.U)) (s : H.Mark) :
    ∃ (J : Hall) (u : Pass J H) (r : H.A) (Q : SNC J.A)
      (z : I → (base (Sp J.A) ⟶ Q.U)) (a : Cart (Sp.map u.ψ) Q.U P.U),
      u.Inlet r ∧ u.lift J.zero = s ∧ (∀ i, (Cart.base _).Comm a (z i) (y i)) ∧
        Module.Free J.A ((Q.U.markCell z).HN 1) := by
  obtain ⟨J,u,r,hu,hs,fr⟩ := LogModel.local_free (H := H) (compatible P y) s 1
  obtain ⟨Q,z,a,ha,f,hf⟩ := base_sections u P y
  exact ⟨J,u,r,Q,z,a,hu,hs,ha,fr hf⟩

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.marked_open
#print axioms JSP1045.BettiFrame.Family.Presents.pull

