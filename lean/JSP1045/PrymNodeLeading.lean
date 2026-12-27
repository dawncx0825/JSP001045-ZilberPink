import JSP1045.PrymNodeRetained

/-! Near a retained point, the leading coefficient is the product
of the section and a regular ordinary differential coefficient.
This single coefficient works even at the zero of the section. -/
noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch
variable {K : Type} [Field K] {P : SNC K} {x : P.bar.X}
    {s v a w : P.bar.X.Raw} {m : (omega P.bar).Raw} {l : (logOmega P).Raw}

theorem InBasis.retained_near [DivisorFacts] (hx : x ∈ Set.range P.j.hom)
    (chart : P.bar.π.Chart x (fun _ : Unit => s x))
    (hm : InBasis P.bar v s m a x)
    (eq : poleMap P x (m x) = w x • l x)
    (hs : P.bar.X.RegAt x s) (ha : P.bar.X.RegAt x a)
    (hw : P.bar.X.RegAt x (v*w)) (hl : (logOmega P).RegAt x l) :
    ∃ r : P.bar.X.Raw, P.bar.X.RegAt x r ∧ ∀ᶠ z in 𝓝 x,
      a z = v z * w z * r z ∧ l z = r z • (P.family.diff.stalk z).dx (s z) := by
  obtain ⟨u,e,d⟩ := hm.retained hx chart eq
  obtain ⟨r,hr,er⟩ := P.bar.X.exists_regAt u
  have h : P.bar.X.RegAt x ((v*w)*r) := hw.mul hr
  have e' : a x = ((v*w)*r) x := by simp only [Pi.mul_apply,er,e]
  let q : (logOmega P).Raw := fun z => (P.family.diff.stalk z).dx (s z)
  have hq : (logOmega P).RegAt x q := P.family.diff.map_dx.regAt (P.bar.X.regAt_𝒪.mpr hs)
  have k : (logOmega P).RegAt x (r • q) := (P.bar.X.regAt_𝒪.mpr hr).smul hq
  have d' : l x = (r • q) x := by
    change l x = r x • _
    rw [er]
    exact d
  exact ⟨r,hr,(ha.eventuallyEq h e').and (hl.eventuallyEq k d')⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.InBasis.retained_near
