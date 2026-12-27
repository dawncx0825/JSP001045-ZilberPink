import JSP1045.PrymDivClassAll
import JSP1045.PrymGeometric
import JSP1045.PrymDivProbe

/-! Realize the moving equation over any extension ring of the
punctured parameter chart; no inversion of extra direction
parameters is necessary. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Limits Function
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

theorem cover_dimension {S : Scheme.{0}} {X Y : SFT S} [IsLocallyNoetherian X.X]
    [Smooth X.π] [Smooth Y.π] {L : X.X.Line} {d : X.X.Raw} {y : Y.X.Raw}
    (p : Y ⟶ X) (r : RootUniversal L d p.hom y) (rd : (L^2).Reg d)
    (two : ∀ x, IsUnit (2 : X.X.Os x)) (z : Y.X) :
    Y.π.rdim z = X.π.rdim (p.hom z) := by
  have sm : (p.hom ≫ X.π).SmoothAt z := by rw [p.over];exact Y.π.smoothAt z
  rw [← p.over]
  by_cases hz : IsUnit (d (p.hom z))
  · have e := r.etale rd hz (two _)
    rw [e.smoothAt.rdim_comp (X.π.smoothAt _),e.rdim,zero_add]
  · exact (r.ramified rd hz (r.simple_branch rd (X.π.smoothAt _) sm (two _) hz)).2

variable {K J : Hall} {A : SchFT K.A} {M : A.X.Line} {s h : A.X.Raw}
    {W : BranchSystem M s h A.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u C)
    {R : Type} [CommRing R] {X : SchFT R} {ρ : C.star.U.A →+* R}
    {i : X.X ⟶ P.Y}

theorem smooth_equation (sq : IsPullback i X.π P.p (Sp.map ρ)) :
    ∃ (Y : SchFT R) (p : Y ⟶ X) (j : SFT.Cart (Sp.map ρ) Y P.curve),
      Smooth Y.π ∧ IsPullback j.hom p.hom P.D.p i ∧
      RootUniversal (i.lineMap (P.q.lineMap M))
        (Node.disc (i.rawMap (P.q.rawMap s)) (i.rawMap (P.q.rawMap h))
          (X.π.spCoord (ρ (C.star.loc.ψ C.t)))
          (∑ l, X.π.spCoord (ρ (C.star.loc.ψ (C.k l))) * i.rawMap (P.q.rawMap (W.w l))))
        p.hom (j.hom.rawMap P.D.y) := by
  have a := IsPullback.of_hasPullback P.D.p i
  have b := a.paste_vert sq
  have := P.smooth
  have sm : Smooth (pullback.snd P.D.p i ≫ X.π) := MorphismProperty.of_isPullback (P := @Smooth) b P.smooth
  have := P.proper
  have : IsProper (pullback.snd P.D.p i ≫ X.π) := MorphismProperty.of_isPullback (P := @IsProper) b P.proper
  have : IsSFT (pullback.snd P.D.p i ≫ X.π) := {}
  let Y : SchFT R := ⟨_,pullback.snd P.D.p i ≫ X.π⟩
  let p : Y ⟶ X := ⟨pullback.snd P.D.p i,rfl⟩
  let j : SFT.Cart (Sp.map ρ) Y P.curve := ⟨pullback.fst _ _,b⟩
  refine ⟨Y,p,j,sm,a,?_⟩
  have eq (r : C.star.U.A) : i.rawMap (P.p.spCoord r) = X.π.spCoord (ρ r) := by
    rw [← Scheme.Hom.comp_spCoord,sq.w,Scheme.Hom.spCoord_comp_map]
  have E := P.D.universal.baseChange a
  simp only [← FreeBase.linear_identity W C u.ψ P.pb.w,FreeBase.interior,Node.pull,map_sum,map_mul,eq] at E
  exact E

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.cover_dimension
#print axioms JSP1045.Prym.Graph.smooth_equation
end

/-! The pullback square relating a double cover on the punctured
parameter chart to the logarithmic calculation on the coefficient
curve. The resulting equation holds before evaluating at any complex
point. -/
noncomputable section
set_option maxHeartbeats 280000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Limits Function
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {K J : Hall} {A : SchFT K.A} {M : A.X.Line} {s h : A.X.Raw}
    {W : BranchSystem M s h A.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u C)
    {R k : Type} [CommRing R] [Field k] {X : SchFT R} {ρ : C.star.U.A →+* R}
    {Q : SNC k} {σ : K.A →+* k} {φ : k →+* R}
    (a : SFT.Cart (Sp.map σ) Q.bar A) (q : SFT.Cart (Sp.map φ) X Q.bar)

theorem actual_family
    (e : φ.comp σ = ρ.comp ((C.star.loc.ψ.comp C.x.ψ).comp u.ψ)) :
    ∃ (Y : SchFT R) (p : Y ⟶ X) (j : SFT.Cart (Sp.map ρ) Y P.curve),
      Smooth Y.π ∧
      j.hom ≫ P.D.p ≫ P.q = p.hom ≫ q.hom ≫ a.hom ∧
      RootUniversal (q.hom.lineMap (a.hom.lineMap M))
        (movingDisc (P := Q) (X := X) (ρ (C.star.loc.ψ C.t))
          (fun l => ρ (C.star.loc.ψ (C.k l)))
          q.hom (a.hom.rawMap s) (a.hom.rawMap h) (fun l => a.hom.rawMap (W.w l)))
        p.hom (j.hom.rawMap P.D.y) := by
  have t := q.pb.paste_horiz a.pb
  rw [← Sp.map_comp,e,Sp.map_comp] at t
  let i := P.pb.lift _ _ (t.w.trans (Category.assoc ..).symm)
  have iq : i ≫ P.q = q.hom ≫ a.hom := P.pb.lift_fst ..
  have ip : i ≫ P.p = X.π ≫ Sp.map ρ := P.pb.lift_snd ..
  have sq : IsPullback i X.π P.p (Sp.map ρ) := by
    apply IsPullback.of_right _ ip P.pb
    rw [iq]
    exact t
  obtain ⟨Y,p,j,sm,pb,eq⟩ := smooth_equation P sq
  refine ⟨Y,p,j,sm,?_,?_⟩
  · rw [← Category.assoc j.hom P.D.p P.q,pb.w,Category.assoc,iq]
  have l : i.lineMap (P.q.lineMap M) = q.hom.lineMap (a.hom.lineMap M) := by
    rw [← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,iq,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]
  rw [l] at eq
  have hr (r : A.X.Raw) : i.rawMap (P.q.rawMap r) = q.hom.rawMap (a.hom.rawMap r) := by
    rw [← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,iq,Scheme.Hom.comp_rawMap,RingHom.comp_apply]
  simpa only [movingDisc,hr] using eq

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.actual_family
end

