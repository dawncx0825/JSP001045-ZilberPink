import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-! The differential of a product of crossing parameters is surjective
off the central divisor, even when its equation includes a local unit. -/
noncomputable section
namespace JSP1045.Prym.Node
open AlgebraicGeometry CategoryTheory IsLocalRing Filter Topology
variable {X S : Scheme.{0}} {f : X ⟶ S} {x : X}
  {a b u : X.Os x}

abbrev cross {R : Type} (a b : R) : Unit ⊕ Unit → R :=
  Sum.elim (fun _ => a) (fun _ => b)

lemma absorb (c : f.Coord x (cross a b)) (na : ¬ IsUnit a) (hu : IsUnit u) :
    f.Coord x (cross (u*a) b) := by
  refine ⟨c.fpAt,(RingHom.formalCoord_iff_surjective_evalPi c.smoothAt.formal
    c.fpAt.essFiniteType (residue _)).mpr ?_⟩
  intro w
  have ru := (hu.map (residue _)).ne_zero
  have ra : residue _ a = 0 := (residue_eq_zero_iff _).mpr na
  obtain ⟨d,hd⟩ := c.formal.surjective_evalPi (residue _)
    (cross (w (.inl ()) / residue _ u) (w (.inr ())))
  have da : d a = w (.inl ()) / residue _ u := congrFun hd (.inl ())
  refine ⟨d,funext ?_⟩
  rintro (⟨⟩|⟨⟩)
  · change d (u*a) = _
    rw [d.leibniz,ra,zero_mul,add_zero,da,mul_div_cancel₀ _ ru]
  · exact congrFun hd (.inr ())

lemma product (c : f.Coord x (cross a b)) (ha : IsUnit a) :
    f.Coord x (fun _ : Unit => a*b) := by
  refine ⟨c.fpAt,(RingHom.formalCoord_iff_surjective_evalPi c.smoothAt.formal
    c.fpAt.essFiniteType (residue _)).mpr ?_⟩
  intro w
  have ra := (ha.map (residue _)).ne_zero
  obtain ⟨d,hd⟩ := c.formal.surjective_evalPi (residue _) (cross 0 (w () / residue _ a))
  have da : d a = 0 := congrFun hd (.inl ())
  have db : d b = w () / residue _ a := congrFun hd (.inr ())
  refine ⟨d,funext ?_⟩
  rintro ⟨⟩
  change d (a*b) = _
  rw [d.leibniz,da,mul_zero,add_zero,db,mul_div_cancel₀ _ ra]

lemma near {t : X.Raw} (rt : X.RegAt x t)
    (c : f.Coord x (cross a b)) (na : ¬ IsUnit a) (hu : IsUnit u)
    (e : t x = u*a*b) :
    ∀ᶠ y in 𝓝 x, IsUnit (t y) → f.Coord y (fun _ : Unit => t y) := by
  have k := absorb c na hu
  obtain ⟨A,ra,hA⟩ := X.exists_regAt (u*a)
  obtain ⟨B,rb,hB⟩ := X.exists_regAt b
  have h : f.Coord x (fun i => cross A B i x) := by
    have q : (fun i => cross A B i x) = cross (u*a) b := by
      funext i; cases i
      · exact hA
      · exact hB
    rw [q]
    exact k
  have r (i) : X.RegAt x (cross A B i) := by
    cases i
    · exact ra
    · exact rb
  have he := rt.eventuallyEq (ra.mul rb) (show t x = A x * B x by rw [hA,hB,e])
  filter_upwards [h.eventually (cross A B) r,he] with y hy eq
  have ey : t y = A y * B y := eq
  rw [ey]
  intro v
  have q : (fun i => cross A B i y) = cross (A y) (B y) := by funext i; cases i <;> rfl
  rw [q] at hy
  exact product hy (isUnit_of_mul_isUnit_left v)

end JSP1045.Prym.Node
#print axioms JSP1045.Prym.Node.near
