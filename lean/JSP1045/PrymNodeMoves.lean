import JSP1045.PrymNodeOrbit
import JSP1045.PrymPathAdic

/-! A test involving only two lifted paths in the incidence variety.
Taking powers to fix all other points is automatic. -/
noncomputable section
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence Betti Cell PathShear
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {S R : Scheme.{0}} {U D : SFT S} {Y : SFT R} {f : S ⟶ R}
    {T : Type} [TopologicalSpace T] {s : C(T,S.pt ℂ)} {x : T}
    {b : Cart f U Y} {u : D ⟶ U}

structure Sweeps (b : Cart f U Y) (u : D ⟶ U) (s : C(T,S.pt ℂ))
    (x : T) : Prop where
  pair (i j k l : D.pt (s x)) : i ≠ j → k ≠ l →
    ∃ q : Path x x, (∀ t, f.pt (s (q t)) = f.pt (s x)) ∧
      Nonempty (Rise q i k) ∧ Nonempty (Rise q j l)
  motion : ∃ i j : D.pt (s x), ∀ γ : Path (u.an (s x) i) (u.an (s x) i),
    ∃ (q : Path x x) (hq : ∀ t, f.pt (s (q t)) = f.pt (s x)) (l : Rise q i i) (r : Rise q j j),
      loopClass (see b u s hq l) = loopClass γ ∧ loopClass (see b u s hq r) = 0

set_option maxHeartbeats 550000 in
theorem Sweeps.scalars (w : Sweeps b u s x) (K : Type) [Field K] [CharZero K]
    [PathConnectedSpace (U.pt (s x))] [Etale D.π] [IsProper D.π] [Scheme.IsSeparated D.X]
    (h : (Cell.pair u).Stiff (anOver _) s) (m : (single U).Stiff (anOver _) s) :
    Scalars K (fun z : Path.Homotopic.Quotient x x => h.tr K 1 z) := by
  let c := (cover D).covering
  have : Finite (D.pt (s x)) := (cover D).finite (s x)
  have : DiscreteTopology (D.pt (s x)) := (c (s x)).discreteTopology_fiber
  let G := {q : Path x x // ∀ t, f.pt (s (q t)) = f.pt (s x)}
  obtain ⟨i,j,moves⟩ := w.motion
  refine cell_scalars K h m b (fun g : G => g.val) (fun g => g.property)
    (fun g => step s c g.val) (fun g => tracks c s g.val) ?_ i j ?_
  · intro d e y z de yz
    obtain ⟨q,hq,⟨l⟩,⟨r⟩⟩ := w.pair d e y z de yz
    exact ⟨⟨q,hq⟩,l.terminus c,r.terminus c⟩
  · intro C γ
    obtain ⟨q,hq,l,r,e,z⟩ := moves γ
    let a := step s c q
    obtain ⟨t,ht,y,v,i₀,i₁,i₂⟩ := repeat_rise c b u hq l r (orderOf a) (orderOf_pos a)
    have one : step s c t = 1 := i₀.trans (pow_orderOf_eq_one a)
    rw [e] at i₁
    rw [z,smul_zero] at i₂
    exact ⟨⟨t,ht⟩,one,y.inProbe,v.inProbe,_,orderOf_pos a,i₁,i₂⟩

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {B C : SchFT H.A} {g : Sp H.A ⟶ R} {d : Cart g C Y} {j : B ⟶ C}
    {X : ArithmeticSystem 2 H n} {a : Marking H n (Cell.pair j) 1} {t : H.Mark}

theorem Sweeps.adic (w : Sweeps d j H.seat (H.loc t))
    [PathConnectedSpace (C.pt (H.seat (H.loc t)))] [Etale B.π] [IsProper B.π]
    [Scheme.IsSeparated B.X] (h : (Cell.pair j).Stiff (anOver _) H.seat)
    (m : (single C).Stiff (anOver _) H.seat) (frame : a.DefinesArithmeticTransport X) :
    Scalars ℚ_[2] (sailAction X t) :=
  adic_scalars h frame t (w.scalars ℚ h m)

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Sweeps.adic
