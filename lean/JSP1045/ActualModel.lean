import JSP1045.FibreWindow

/-! For any fixed ambient semiabelian variety and closed subvariety,
produce a marked model over every irreducible closed stratum. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open BettiFrame.Family
variable {G : AGp (Sp ℂ)} {d : G.SemiData} {Y Z : Set (Points d)}
    {H J : Hall} {B : AGp (Sp H.A)}

lemma Reads.member {f : Hom J H} {a : AGp.Cart (Sp.map H.a.toRingHom) G B}
    {i : Sp J.A ⟶ B.alg.X} {j : J.Pt → Points d}
    (h : Reads d f a i j) {T : Set B.alg.X}
    (eq : Z = (fun x : Points d => a.alg.hom (supp x)) ⁻¹' T)
    (e : T = closure (range i)) :
    ∀ s ∈ locus f, j s ∈ Z := by
  intro s hs
  rw [eq,e]
  change a.alg.hom (points (Points d) (j s)).val.support ∈ closure (range i)
  rw [← Scheme.pt.support_pt]
  change (a.alg.hom.pt (j s).val).support ∈ _
  rw [h.at_pt hs,Scheme.pt.support_pt]
  exact subset_closure (mem_range_self _)

set_option maxHeartbeats 800000 in
theorem actual_model [Resolution] (cy : ZC Y) (s : Z ⊆ Y) (iz : ZI Z) (cz : ZC Z) :
    ∃ (J : Hall) (Q : SNC J.A) (y : Option (Fin 1) → (SFT.base (Sp J.A) ⟶ Q.U))
      (x : Points d), Complex.I ∈ J.E ∧ Function.Injective J.a.toRingHom ∧ x ∈ Z ∧
      PresentsAt d Q y J.a x ∧ Nonempty (Model d Y Z Q y) := by
  let T : Bool → Set (Points d) := fun b => if b then Y else Z
  obtain ⟨H,B,P,a,E,hi,inj,_,e,_,closed⟩ :=
    spread_group_closed d T (by intro b; cases b <;> [exact cz;exact cy]) ∅
  obtain ⟨J,f,i,x,imm,inj',anch,o,hx,ex,cl⟩ := hall_dense a iz cz
  obtain ⟨j,h⟩ := choose_chart d f a i o
  obtain ⟨y,pr⟩ := moving f P e a j i o h
  obtain ⟨l,b⟩ := h.over_pt (s := J.a) o ex
  have z : ∀ t ∈ locus f, j t ∈ Z :=
    h.member (closed false).2.1 ((closed false).2.2.trans cl.symm)
  let : Fact (ZLC (locus f)) := ⟨(closed_locus f).zlc⟩
  refine ⟨J,_,y,x,f.le hi,inj',hx,?_,from_locus f inj j (h.chart o)
    (fun t ht => s (z t ht)) (h.window o inj' iz cz hx ex cl)
    (h.tag (closed true).2.1) pr⟩
  exact b ▸ pr J.a l

end JSP1045.HallTile
