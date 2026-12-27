import JSP1045.PrymDivFactorEdge
import JSP1045.PrymDivTimeSquare

/-! On the one-point clock face, transporting a loop to another base point
does not change its projection. Scalar factors and Tate characters are
unchanged under this same transport. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport Coefficients
open FlagGeneration.CurveDetection
variable {S D J : Hall} {x : S.Pt} {y : D.Pt}

private lemma point_sail (u : Hom S J) (h : Subsingleton J.Pt)
    {x v : S.Pt} {w : J.Pt} (p : Path x v)
    (i : u.pt x = w) (j : u.pt v = w) :
    u.send i j (S.sail (.mk p)) = .refl _ := by
  have a : x.toRingHom.comp u.ψ = w.toRingHom := congrArg (forget J) i
  have b : v.toRingHom.comp u.ψ = w.toRingHom := congrArg (forget J) j
  refine (congrArg (send u.ψ a b) (sail_forget S p)).symm.trans ?_
  exact (send_sail u.ψ a b (p.map (forget S).continuous) (Path.refl w.toRingHom)
    (fun t => congrArg (forget J) (h.elim (u.pt (p t)) w))).trans (sail_refl _)

theorem clock_base (g : Hom D S) (u : Hom S J) (v : Hom D J)
    (e : g.ψ.comp u.ψ = v.ψ) (h : Subsingleton J.Pt)
    (i : y.toRingHom.comp v.ψ = (u.pt x).toRingHom)
    (F : Factor S) (r : D.Route y y) :
    ∃ q : S.Route x x, send u.ψ rfl rfl q = send v.ψ i i r ∧
      S.chi 2 q = D.chi 2 r ∧ F.tr q = (F.pull g).tr r := by
  let p := PathConnectedSpace.somePath x (g.pt y)
  let q := ((S.sail (.mk p)).trans (g.send rfl rfl r)).trans (S.sail (.mk p.symm))
  refine ⟨q,?_,?_,?_⟩
  · have j := h.elim (u.pt (g.pt y)) (u.pt x)
    have k : (g.pt y).toRingHom.comp u.ψ = (u.pt x).toRingHom := congrArg (forget J) j
    have eq : u.send rfl rfl q = u.send j j (g.send rfl rfl r) := by
      unfold q
      rw [u.send_trans rfl j rfl,u.send_trans rfl j j,point_sail u h p rfl j,
        point_sail u h p.symm j rfl,Site.FPath.refl_trans,Site.FPath.trans_refl]
    exact eq.trans ((send_send g.ψ rfl rfl u.ψ k k r).trans (send_congr e _ _ i i r))
  · unfold q
    rw [Hall.chi_trans,Hall.chi_trans,Hall.chi_sail,Hall.chi_sail,one_mul,mul_one,g.chi_send]
  unfold q
  rw [F.trans,F.trans,F.sail,F.sail,one_mul,mul_one]
  rfl

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

lemma empty_face (g : Hom D S) (u : Hom S (standard E).D) (v : Hom D (standard E).D) :
    g.ψ.comp u.ψ = v.ψ := by
  apply (standard E).face.ext_ring
  · intro z
    exact ((u.comp g).comm z).trans (v.comm z).symm
  · intro i; exact i.elim

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.clock_base
#print axioms JSP1045.Prym.Cusp.empty_face
