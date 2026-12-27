import JSP1045.PrymDivOpen
import JSP1045.PrymDivTube

/-! The good parameter set is the analytification of an open subscheme. -/
noncomputable section
set_option maxHeartbeats 125000
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Scheme Set Filter SFT
open OAI.NumberTheory.Transcendence Analytic
open LineBundle

section
variable {S Y : Scheme.{0}} {f : Y ⟶ S} {A : Y.Line} {d : Y.Raw}

def simpleAt (f : Y ⟶ S) (d : Y.Raw) :=
  {y : Y | ¬ IsUnit (d y) → f.Coord y (fun _ : Unit => d y)}

lemma simpleAt_open (hd : A.Reg d) : IsOpen (simpleAt f d) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  by_cases hu : IsUnit (d x)
  · exact ((hd x).eventually_isUnit hu).mono fun _ he hn => (hn he).elim
  obtain ⟨u,hu'⟩ := A.exists_frame' x
  let b := (u⁻¹).val * d
  have e (z : Y) : Ideal.span (range fun _ : Unit => b z) =
      Ideal.span (range fun _ : Unit => d z) := by
    rw [range_const,range_const]
    exact Ideal.span_singleton_mul_left_unit (Pi.isUnit_iff.mp (u⁻¹).isUnit z) (d z)
  have hc := (hx hu).of_same_span (by simpa [Ideal.span_singleton_eq_top] using hu)
    (e x) (le_refl _)
  have hf := Scheme.Hom.Coord.eventually (fun _ : Unit => b) hc
    (fun _ => hu'.frame_iff'.mp (hd x))
  filter_upwards [hf] with z hz
  exact fun hn => hz.of_same_span (by rw [e z];simpa [Ideal.span_singleton_eq_top] using hn)
    (e z).symm (le_refl _)

lemma simpleAt_pull_iff [Smooth f] {k : Type} [Field k] {T : Scheme.{0}}
    {a : T ⟶ Y} {π : T ⟶ Sp k} {q : S.pt k}
    (sq : IsPullback a π f q.hom) (d : Y.Raw) :
    q.support ∉ f '' (simpleAt f d)ᶜ ↔ ∀ x : T, x ∈ simpleAt π (a.rawMap d) := by
  have eq (t : Sp k) : q.hom t = q.support := congrArg q.hom (Subsingleton.elim _ _)
  constructor
  · intro h x hn
    have e : f (a x) = q.support := by
      rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply,eq]
    have hs : a x ∈ simpleAt f d := by_contra fun h' => h ⟨_,h',e⟩
    exact (hs (mt (a.isUnit_rawMap d _).mpr hn)).baseChange sq
  · rintro h ⟨y,hy,e⟩
    obtain ⟨x,rfl,_⟩ := exists_preimage_of_isPullback sq y (Classical.arbitrary (Sp k))
      (e.trans (eq _).symm)
    exact hy (fun hn => Transverse.coord_down sq.w x (h x (mt (a.isUnit_rawMap d _).mp hn)))

end

variable {X : SchFT ℂ} {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)

abbrev V := Params W.ι ℂ
abbrev proj := (X.snd W.V).hom
abbrev pr₁ := (X.fst W.V).hom

def universal := W.proj.linCombo MvPolynomial.X (fun i => W.pr₁.rawMap (W.w i))

lemma universal_reg : (W.pr₁.lineMap (L^2)).Reg W.universal :=
  W.proj.reg_sum_spCoord (fun i => (W.gen.reg i).pull W.pr₁) _

lemma universal_at (q : W.V.ratPt) :
    ∃ i : X.X ⟶ (X.prod W.V).X, IsPullback i X.π W.proj q.val.hom ∧
      i.rawMap W.universal = W.sectionAt (Params.coord q) := by
  let P : Perturbation W.ι X := ⟨0,fun _ => 0,X.X.regOn_zero _,fun _ => X.X.regOn_zero _⟩
  obtain ⟨i,sq,eq,_⟩ := P.fiber_square q
  refine ⟨i,sq,?_⟩
  have e : i ≫ W.proj = X.π ≫ Sp.map q.val.toRingHom :=
    sq.w.trans (congrArg (X.π ≫ ·) (Sp.map_pre q.val.hom).symm)
  have h (j : W.ι) : i.rawMap (W.pr₁.rawMap (W.w j)) = W.w j := by
    rw [← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,pr₁,eq,Scheme.Hom.id_rawMap,RingHom.id_apply]
  rw [universal,Scheme.Hom.rawMap_linCombo _ _ _ _ _ _ e]
  simp only [h]
  rfl

lemma good_is_algebraic [Smooth X.π] [IsProper X.π] :
    ∃ U : W.V.X.Opens, ∀ q : W.V.ratPt, Params.coord q ∈ W.good ↔ q.val.support ∈ U := by
  have : IsProper W.proj := MorphismProperty.of_isPullback (prod_pb X W.V) inferInstance
  have : Smooth W.proj := MorphismProperty.of_isPullback (prod_pb X W.V) inferInstance
  refine ⟨⟨(W.proj '' (simpleAt W.proj W.universal)ᶜ)ᶜ,
    (W.proj.isClosedMap _ (simpleAt_open W.universal_reg).isClosed_compl).isOpen_compl⟩,?_⟩
  intro q
  obtain ⟨i,sq,eq⟩ := W.universal_at q
  have h := simpleAt_pull_iff sq W.universal
  rw [eq] at h
  exact h.symm

lemma open_good [Smooth X.π] [IsProper X.π] : IsOpen W.good := by
  obtain ⟨U,hU⟩ := W.good_is_algebraic
  let c (u : W.ι → ℂ) := Params.mkPt (Sp.pt (RingHom.id ℂ)) u
  have hc : Continuous (fun u => (c u).val) := by
    apply Sp.continuous_pt
    intro r
    change Continuous (fun u => MvPolynomial.eval₂Hom (Sp.pt (RingHom.id ℂ)).toRingHom u r)
    rw [Sp.toRingHom_pt]
    exact cont_eval r
  have e : W.good = (fun u => (c u).val.support) ⁻¹' (U : Set W.V.X) := by
    ext u
    change u ∈ W.good ↔ (c u).val.support ∈ U
    rw [← hU]
    simp [c]
  rw [e]
  exact U.isOpen.preimage (pt.continuous_support.comp hc)

lemma path_good [Connectivity] [Smooth X.π] [IsProper X.π] (hd : ∀ x, X.π.rdim x = 1) :
    IsPathConnected W.good := by
  obtain ⟨U,hU⟩ := W.good_is_algebraic
  have : PreirreducibleSpace W.V.X :=
    inferInstanceAs (PreirreducibleSpace (PrimeSpectrum (MvPolynomial W.ι ℂ)))
  have cont : Continuous (Params.coord : W.V.ratPt → _) :=
    continuous_pi fun i => (Sp.continuous_toRingHom_apply _ _).comp continuous_subtype_val
  have anypair (x y) (hx : x ∈ W.good) (hy : y ∈ W.good) : JoinedIn W.good x y := by
    obtain ⟨a,rfl⟩ := (Params.ptEquiv (ι := W.ι) (Sp.pt (RingHom.id ℂ))).surjective x
    obtain ⟨b,rfl⟩ := (Params.ptEquiv (ι := W.ι) (Sp.pt (RingHom.id ℂ))).surjective y
    apply ((joined_open U a b ((hU _).mp hx) ((hU _).mp hy)).map cont.continuousOn).mono
    rintro _ ⟨z,hz,rfl⟩
    exact (hU _).mpr hz
  obtain ⟨u,hu⟩ := (W.general_good hd).exists
  exact ⟨u,hu,fun y => anypair u y hu⟩

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.good_is_algebraic
