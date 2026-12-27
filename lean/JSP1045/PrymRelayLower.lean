import JSP1045.PrymRelayEpi
import JSP1045.PrymChosenFrame

/-! Reduction to the relative panel on the smaller moving chart.
The epimorphism is already defined on a section through its origin. -/
noncomputable section
set_option maxHeartbeats 590000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients
open HallTile BettiFrame BettiFrame.Family Central
attribute [local instance high] RemainingTests._proof_1

def Lower (N : ℕ) : Prop :=
  ∀ {H K J R : Hall} {I : Type} [Finite I] [Nontrivial I] {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    (G : Family (K := F.a.J) M')
    {d : ℕ} (W : Panel 2 H (Fin d)) (v : Pass K H) (x : Pass R K)
    (u : Pass J F.a.J) (c : Pass R J)
    (E : F.Split) {Y : SNC J.A} {D : SchFT J.A} {i : D ⟶ Y.U}
    {r : Cart (Sp.map u.ψ) Y.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D (nodes (X := F.Z.U) E F.regular)}
    (_ : t.Comm r i (glue E F.regular))
    {l : ℕ} (Q : Panel 2 J (Fin l))
    (k : Marking J (Fin l) (Cell.pair i) 1)
    (b : Basis (Fin l) J.A ((Cell.pair i).HN 1))
    (π : (Q.pull c).Map ((W.pull v).pull x)),
    W.Sound → W.Integral → W.BettiIntegral → Moderate W.P →
    Injective K.a.toRingHom → Injective z → (∀ x, X.U.π.rdim x = 1) →
    PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))) →
    M'.m = forgetMarks F.m → G.b.bar.hom.lineMap M'.m.L = G.m.L → Mobile G →
    DenseFinite v → v.Pointed → x.Principal → x.Pointed → u.Pointed → u.Principal →
    c.Pointed → (∀ i, (u.comp c).ψ (F.a.coord i) = 0) → π.Epi → Nontrivial (D.pt (J.seat J.a)) →
    k.Lattice → k.DefinesPeriodFrame b Q → Q.Sound → Q.Integral → Q.BettiIntegral →
    (∀ s : J.Mark, Scalars ℚ_[2] (sailAction Q.toArithmeticSystem s)) → Generated W

theorem Lower.generated {N : ℕ} (test : Lower N) (high : 2 < N) : GeneratedCurves := by
  intro H X y ih ax dx iy cp
  obtain ⟨K,e,Q,z,a,l,m,d,M,de,et,cx,fr,lat,snd,int,bet,gr,inj,aff,dim,iz,pc⟩ :=
    choose_frame X y ih ax dx iy cp none
  refine ⟨K,e,Q,z,a,l,m,d,M,de,et,cx,fr,?_⟩
  obtain ⟨U⟩ := universal fr inj dim iz pc N
  obtain ⟨A,G,hm,hl,mobile⟩ := U.expansion_line fr inj dim iz pc high
  obtain ⟨E,J,u,Y,D,i,r,t,n,W,k,b,R,c,π,pu,hu,ht,la,frame,so,it,be,sc,pg,hp,zr,epi⟩ := U.R
  obtain ⟨a,b₀,base⟩ := pull_marked fr U.g U.a.U U.marks
  have hd (x) := (Scheme.Hom.rdim_baseChange U.a.U.pb x).trans (dim _)
  have iw : Injective U.w := by
    have h := separate U.a.U U.pg U.marks inj iz
    intro i j e
    apply (markPt (U.B.seat U.B.a) (Option (Fin 1))).injective
    apply h
    change (markMap U.w).pt _ = (markMap U.w).pt _
    rw [markMap_pt,markMap_pt,e]
  obtain ⟨et,pr,cl,sep⟩ := U.F.pull_geometry hd E u r i t ht
  have nt := (U.F.special_epi u r E t ht hu pu U.inj iw base frame).1
  rw [K.loc_zero] at pc
  let j := U.a.U.ptHomeo (U.g.toHom.seatOfEq U.pg.anchored)
  have cp : PathConnectedSpace (U.Z.U.pt (U.B.seat (U.B.loc U.B.zero))) := by
    rw [Hall.loc_zero]
    exact j.symm.surjective.pathConnectedSpace j.symm.continuous
  have pt := U.F.a.proj_pt.comp (pu.comp pg)
  exact test U.F G M U.g (U.F.a.proj.comp (u.comp c)) u c E ht W k b π
    snd int bet gr U.inj iw hd cp hm hl mobile U.dg U.pg hp pt pu hu pg zr epi nt la frame so it be sc

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Lower.generated
