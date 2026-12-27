import JSP1045.PrymDivActualFamily
import JSP1045.PrymDivWindows
import JSP1045.PrymDivCoeffRing

/-! Choose one class over a ring of parameters before taking periods.
The input may be the ring of a second, reparametrized family. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open OAI.NumberTheory.Transcendence Geo Cell
variable {K R : Type} [Field K] [CommRing R] {P : SNC K}
    {L : P.bar.X.Line} {U V : Opens P.bar.X}
    {s h : P.bar.X.Raw} {ι : Type} [Fintype ι] {v : ι → P.bar.X.Raw}
    {w : CechPair P U V} {X Y : SchFT R} {φ : K →+* R}
    (q : SFT.Cart (Sp.map φ) X P.bar)
    (t : R) (c : ι → R) (p : Y ⟶ X) (y : Y.X.Raw)

structure Written (E : Repaired w L s h v) where
  left : (omega Y).Raw
  right : (omega Y).Raw
  eq_left : y • left = (differential p).rawMap
    (pencilForm (P := P) (X := X) q.over t c E.d.l E.a.l (fun i => (E.b i).l))
  eq_right : y • right = (differential p).rawMap
    (pencilForm (P := P) (X := X) q.over t c E.d.r E.a.r (fun i => (E.b i).r))
  patch : Patched (od Y) (p.hom ⁻¹ᵁ (q.hom ⁻¹ᵁ U)) (p.hom ⁻¹ᵁ (q.hom ⁻¹ᵁ V)) left right
    (overlap p (q.hom.rawMap s) y (q.hom.rawMap w.f))

variable [IsNoetherianRing R] [CharZero K] [Smooth X.π] [Smooth Y.π]

theorem write_class (E : Repaired w L s h v)
    (r : RootUniversal (q.hom.lineMap L)
      (movingDisc (X := X) (P := P) t c q.hom s h v) p.hom y)
    (dim : ∀ x, P.U.π.rdim x = 1)
    (rs : L.Reg s) (rh : (L^2).Reg h) (rv : ∀ i, (L^2).Reg (v i))
    (cover : U ⊔ V = ⊤) (unit : ∀ x ∈ (U ⊓ V : Opens P.bar.X), IsUnit (s x)) :
    Nonempty (Written q t c p y E) := by
  have : IsLocallyNoetherian X.X := LocallyOfFiniteType.isLocallyNoetherian X.π
  have dx (x) : X.π.rdim x = 1 :=
    (Scheme.Hom.rdim_baseChange q.pb x).trans (compact_rdim P dim _)
  have two (x : X.X) : IsUnit (2 : X.X.Os x) := by
    simpa only [← one_add_one_eq_two, map_add, map_one] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : K) ≠ 0)).map
      ((X.π.pt (X.X.ptOs x)).toRingHom.comp φ)
  have rd : ((q.hom.lineMap L)^2).Reg (movingDisc (X := X) (P := P) t c q.hom s h v) := by
    apply Node.reg (rs.pull q.hom)
    · simpa only [map_pow] using rh.pull q.hom
    · exact fun x => (X.π.regAt_spCoord t x).line
    · apply X.π.reg_sum_spCoord
      intro i
      simpa only [map_pow] using (rv i).pull q.hom
  have dy (z) : Y.π.rdim z = 1 := (cover_dimension p r rd two z).trans (dx _)
  obtain ⟨m,n,hm,hn,⟨a⟩⟩ :=
    E.family q.over t c p r rd two dx dy (rs.pull q.hom) cover unit
  exact ⟨⟨m,n,hm,hn,a⟩⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.write_class
end

/-! Pullback of the chosen transverse equation to an arbitrary
coefficient field, including a nontautological specialization of a
larger parameter scheme. -/
noncomputable section
set_option maxHeartbeats 125000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace
open Scheme.Hom Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence

theorem simple_of_transverse {K : Type} [Field K] {X : SchFT K}
    [Smooth X.π] {L : X.X.Line} {s h : X.X.Raw}
    (e : Transverse X.π L s h) :
    ∃ I, SimpleSection X L s I := by
  obtain ⟨I,hi⟩ := exists_ideal_line e.sr
  refine ⟨I,e.sr,hi,snc_iff.mpr fun x => ?_⟩
  by_cases h : IsUnit (s x)
  · refine SNCAt.of_inactive (fun _ => ?_) (X.π.smoothAt x)
    exact (mem_support_iff_stalk_ne_top I).not.mpr
      (not_ne_iff.mpr ((hi x).trans (Ideal.span_singleton_eq_top.mpr h)))
  exact SNCAt.of_coord (fun _ => I.fg.fgAt x) (e.simple x h).2
    (e := Subtype.val) Subtype.val_injective (fun _ => hi x)

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {X : SchFT A} {Y : SchFT B} {Z : SchFT C}
    {f : A →+* B} {g : B →+* C}

theorem cart_factor (a : SFT.Cart (Sp.map f) Y X) (b : SFT.Cart (Sp.map (g.comp f)) Z X) :
    ∃ c : SFT.Cart (Sp.map g) Z Y, c.hom ≫ a.hom = b.hom := by
  have e : b.hom ≫ X.π = (Z.π ≫ Sp.map g) ≫ Sp.map f := by
    rw [b.over,Sp.map_comp,Category.assoc]
  let u := a.pb.lift _ _ e
  have h : u ≫ a.hom = b.hom := a.pb.lift_fst ..
  have k : u ≫ Y.π = Z.π ≫ Sp.map g := a.pb.lift_snd ..
  refine ⟨⟨u,IsPullback.of_right ?_ k a.pb⟩,h⟩
  rw [h,← Sp.map_comp]
  exact b.pb

theorem double_cart {T : Type} [CommRing T] {W : SchFT T} {d : T →+* B}
    (a : SFT.Cart (Sp.map f) Y X) (b : SFT.Cart (Sp.map d) Y W)
    (c : SFT.Cart (Sp.map (g.comp f)) Z X)
    {L : X.X.Line} {s : X.X.Raw} {M : W.X.Line} {w : W.X.Raw}
    (line : a.hom.lineMap L = b.hom.lineMap M)
    (section_eq : a.hom.rawMap s = b.hom.rawMap w) :
    ∃ p : SFT.Cart (Sp.map (g.comp d)) Z W,
      c.hom.lineMap L = p.hom.lineMap M ∧ c.hom.rawMap s = p.hom.rawMap w := by
  obtain ⟨u,hu⟩ := cart_factor a c
  have h := u.pb.paste_horiz b.pb
  rw [← Sp.map_comp] at h
  refine ⟨⟨_,h⟩,?_,?_⟩
  · rw [← hu]
    exact (DFunLike.congr_fun (Scheme.Hom.comp_lineMap u.hom a.hom) L).trans
      ((congrArg (u.hom.lineMap) line).trans (DFunLike.congr_fun (Scheme.Hom.comp_lineMap u.hom b.hom).symm M))
  · rw [← hu]
    exact (DFunLike.congr_fun (Scheme.Hom.comp_rawMap u.hom a.hom) s).trans
      ((congrArg (u.hom.rawMap) section_eq).trans (DFunLike.congr_fun (Scheme.Hom.comp_rawMap u.hom b.hom).symm w))

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.simple_of_transverse
#print axioms JSP1045.Prym.Graph.double_cart
end
