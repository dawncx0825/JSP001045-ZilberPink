import JSP1045.PrymDivSquare

/-! Homogeneous equations for the quadratic cover.
Write [y : s₀ : … : sₙ] in projective space. The last coordinates
generate, so the equations recover y as a section without choosing
a global trivialization. -/
noncomputable section
set_option maxHeartbeats 50000
namespace JSP1045.Prym.Quad
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence PSpace

variable {T : Scheme.{0}} {ι : Type} {A : T.Line} {s : ι → T.Raw}
    {d y z : T.Raw} {t : Option ι → T.Raw} {f : T ⟶ PSpace (Option ι)}

def coords (s : ι → T.Raw) (y : T.Raw) : Option ι → T.Raw
  | none => y
  | some i => s i

lemma generates (hs : A.Generates s) (hy : A.Reg y) : A.Generates (coords s y) := by
  constructor
  · rintro (_ | i)
    · exact hy
    · exact hs.reg i
  · intro x
    obtain ⟨i,h⟩ := hs.exists_isUnit x
    exact ⟨some i,h⟩

lemma coords_unique (hs : A.Generates s) (h : HasCoords f (coords s y))
    (k : HasCoords f (coords s z)) : y = z := by
  funext x
  obtain ⟨i,hi⟩ := hs.exists_isUnit x
  apply hi.mul_right_inj.mp
  have e : y * s i = s i * z := h.cross k none (some i)
  rw [mul_comm] at e
  exact congrFun e x

structure Equations (s : ι → T.Raw) (d : T.Raw) (t : Option ι → T.Raw) : Prop where
  cross (i j : ι) : t (some i) * s j = t (some j) * s i
  quad (i : ι) : t none ^ 2 * s i ^ 2 = t (some i) ^ 2 * d

lemma Equations.pull (h : Equations s d t) {T' : Scheme.{0}} (a : T' ⟶ T) :
    Equations (fun i => a.rawMap (s i)) (a.rawMap d) (fun i => a.rawMap (t i)) :=
  ⟨fun i j => by simpa using congrArg a.rawMap (h.cross i j),
   fun i => by simpa using congrArg a.rawMap (h.quad i)⟩

lemma Equations.scale (h : Equations s d t) (u : T.Raw) :
    Equations s d (fun i => u * t i) :=
  ⟨fun i j => by rw [mul_assoc,mul_assoc,h.cross],
   fun i => by rw [mul_pow,mul_pow,mul_assoc,mul_assoc,h.quad]⟩

lemma Equations.congr (h : Equations s d t) (ht : HasCoords f t)
    {t' : Option ι → T.Raw} (ht' : HasCoords f t') : Equations s d t' := by
  obtain ⟨u,hu⟩ := ht.exists_scale ht'
  rw [← show (fun i => u.val * t i) = t' from funext hu]
  exact h.scale u.val

lemma coords_equations (s : ι → T.Raw) (hy : y^2 = d) :
    Equations s d (coords s y) :=
  ⟨fun i j => mul_comm _ _,fun i => by simp [coords,hy,mul_comm]⟩

lemma Equations.generates (h : Equations s d t) (hs : A.Generates s) (ht : HasCoords f t) :
    ht.line.Generates (fun i => t (some i)) := by
  refine ⟨fun i => ht.generates.reg _,fun x => ?_⟩
  obtain ⟨_ | i,hi⟩ := ht.exists_isUnit x
  · obtain ⟨i,hx⟩ := hs.exists_isUnit x
    refine ⟨i,(isUnit_pow_iff (by decide : 2 ≠ 0)).mp ?_⟩
    have hz : IsUnit ((t (some i) ^ 2 * d) x) := by
      rw [← h.quad]
      exact (hi.pow 2).mul (hx.pow 2)
    exact isUnit_of_mul_isUnit_left hz
  · exact ⟨i,hi⟩

theorem Equations.solve (h : Equations s d t) (hs : A.Generates s) (ht : HasCoords f t) :
    ∃ y : T.Raw, A.Reg y ∧ y ^ 2 = d ∧ HasCoords f (coords s y) := by
  have g := (h.generates hs ht).hasCoords
  obtain ⟨u,hu⟩ := g.exists_scale (g.of_cross hs.exists_isUnit h.cross)
  let y := u.val * t none
  have hc : HasCoords f (coords s y) := ht.scale_of u <| by
    rintro (_ | i)
    · rfl
    · exact hu i
  refine ⟨y,?_,?_,hc⟩
  · rw [hs.unique (M := hc.line) (fun i => hc.generates.reg (some i))]
    exact hc.generates.reg none
  · funext x
    obtain ⟨i,hi⟩ := hs.exists_isUnit x
    have e : y ^ 2 * s i ^ 2 = s i ^ 2 * d := (h.congr ht hc).quad i
    rw [mul_comm] at e
    exact (hi.pow 2).mul_right_inj.mp (congrFun e x)

end JSP1045.Prym.Quad
#print axioms JSP1045.Prym.Quad.Equations.solve
