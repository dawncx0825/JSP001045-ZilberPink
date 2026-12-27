import JSP1045.HallFibre
import JSP1045.MarkOpen

/-! The variable mark is the graph section on the parameter chart.
The other mark is the zero section. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open BettiFrame.Family
variable {G : AGp (Sp ℂ)} {d : G.SemiData} {H J : Hall}
  (f : Hom J H)

lemma point_over {s : J.Pt} (h : s ∈ locus f) :
    Sp.map s.toRingHom ≫ Sp.map f.ψ = Sp.map H.a.toRingHom := by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (congrArg Sol.toRingHom (show f.pt s = H.a from h))

theorem section_pair (P : SNC H.A) {A : SFT (Sp H.A)} (e : P.U = A)
    (a : Cart (Sp.map H.a.toRingHom) G.alg A)
    (j : J.Pt → Points d)
    (k : Option (Fin 1) → (Sp J.A ⟶ A.X))
    (o : ∀ l, k l ≫ A.π = Sp.map f.ψ)
    (eq : ∀ s ∈ locus f, ∀ l,
      ((marked d (j s)).markers l).hom ≫ a.hom = Sp.map s.toRingHom ≫ k l) :
    ∃ y : Option (Fin 1) → (SFT.base (Sp J.A) ⟶ (P.baseChange (Sp.map f.ψ)).U),
      ∀ s ∈ locus f, PresentsAt d (P.baseChange (Sp.map f.ψ)) y s (j s) := by
  subst A
  let b := (P.cart (Sp.map f.ψ)).U
  let y (l) : SFT.base (Sp J.A) ⟶ (P.baseChange (Sp.map f.ψ)).U :=
    ⟨b.pb.lift (k l) (𝟙 _) ((o l).trans (Category.id_comp _).symm),b.pb.lift_snd ..⟩
  have hy (l) : (y l).hom ≫ b.hom = k l := b.pb.lift_fst ..
  refine ⟨y,fun s hs => ?_⟩
  let u := Sp.map s.toRingHom
  let p := (P.baseChange (Sp.map f.ψ)).U.cart u
  let q := (p.comp b).cast (point_over f hs)
  let c := ((Cart.ofIso (a.iso q)).comp p).cast (Category.id_comp u)
  have hc : c.hom ≫ b.hom = a.hom := by
    change ((a.iso q).hom.hom ≫ p.hom) ≫ b.hom = _
    rw [Category.assoc]
    exact a.iso_hom q
  refine ⟨c,fun l => ?_⟩
  apply b.pb.hom_ext
  · erw [Category.assoc,hc,eq s hs l,Category.assoc,hy,Cart.base_hom]
  · erw [Category.assoc,c.over,← Category.assoc, SFT.Hom.over,Category.assoc, SFT.Hom.over]
    simp [u]

theorem moving (P : SNC H.A) {B : AGp (Sp H.A)} (e : P.U = B.alg)
    (a : AGp.Cart (Sp.map H.a.toRingHom) G B)
    (j : J.Pt → Points d)
    (i : Sp J.A ⟶ B.alg.X) (o : i ≫ B.alg.π = Sp.map f.ψ)
    (eq : ∀ s ∈ locus f, (j s).val.hom ≫ a.alg.hom = Sp.map s.toRingHom ≫ i) :
    ∃ y : Option (Fin 1) → (SFT.base (Sp J.A) ⟶ (P.baseChange (Sp.map f.ψ)).U),
      ∀ s ∈ locus f, PresentsAt d (P.baseChange (Sp.map f.ψ)) y s (j s) := by
  let k : Option (Fin 1) → (Sp J.A ⟶ B.alg.X) :=
    fun l => l.elim (Sp.map f.ψ ≫ B.zeroHom.hom) (fun _ => i)
  apply section_pair f P e a.alg j k
  · rintro (_|l)
    · change (Sp.map f.ψ ≫ B.zeroHom.hom) ≫ B.alg.π = _
      rw [Category.assoc,B.zeroHom.over]
      simp
    · exact o
  intro s hs l
  cases l with
  | none =>
    erw [OneMotive.markers_none]
    change G.zeroHom.hom ≫ a.alg.hom = Sp.map s.toRingHom ≫ Sp.map f.ψ ≫ B.zeroHom.hom
    rw [← Category.assoc,point_over f hs]
    exact (comm_zero_section a).eq
  | some l =>
    change (G.asSection ((marked d (j s)).u ((marked d (j s)).index (some l)))).hom ≫ _ = _
    erw [marker_eval d (j s) (some l)]
    change (G.asSection ((1 : ℤ) • j s)).hom ≫ _ = _
    erw [one_zsmul,section_hom]
    exact eq s hs

end JSP1045.HallTile
