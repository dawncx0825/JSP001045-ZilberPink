import JSP1045.PrymLinear

/-! Transversality descends from a geometric fiber and is open over a proper base. -/
noncomputable section
set_option maxHeartbeats 63000
namespace JSP1045.Prym.Transverse
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Set
open OAI.NumberTheory.Transcendence

variable {S X T Z : Scheme.{0}} {f : X ⟶ S} {L : X.Line} {s h : X.Raw}
    {a : Z ⟶ X} {p : Z ⟶ T} {g : T ⟶ S}

lemma coord_down [Smooth f] (e : a ≫ f = p ≫ g) (z : Z)
    (hc : p.Coord z (fun _ : Unit => a.rawMap s z)) :
    f.Coord (a z) (fun _ : Unit => s (a z)) := by
  let b := Z.ptOs z
  have hb : b.support = z := pt.support_ptOs _
  have ha : (a.pt b).support = a z := by rw [pt.support_pt,hb]
  rw [← hb] at hc
  rw [← ha,Hom.coord_iff_surjective_tangentEval (a.pt b) (f.smoothAt _)]
  intro w
  obtain ⟨v,hv⟩ := (Hom.Coord.surjective_tangentEval (x := b) hc) w
  refine ⟨a.dPt g e rfl v,funext fun i => ?_⟩
  exact congrFun hv i

def good (f : X ⟶ S) (s h : X.Raw) : Set X :=
  {x | ¬ IsUnit (s x) → IsUnit (h x) ∧ f.Coord x (fun _ : Unit => s x)}

lemma open_good (hs : L.Reg s) (hh : (L^2).Reg h) : IsOpen (good f s h) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  by_cases hu : IsUnit (s x)
  · exact ((hs x).eventually_isUnit hu).mono fun _ he hn => (hn he).elim
  obtain ⟨hhx,hc⟩ := hx hu
  obtain ⟨u,hu'⟩ := L.exists_frame' x
  let b := (u⁻¹).val * s
  have e (z : X) : Ideal.span (range fun _ : Unit => b z) =
      Ideal.span (range fun _ : Unit => s z) := by
    rw [range_const,range_const]
    exact Ideal.span_singleton_mul_left_unit (Pi.isUnit_iff.mp (u⁻¹).isUnit z) (s z)
  have hc' := hc.of_same_span (by simpa [Ideal.span_singleton_eq_top] using hu) (e x) (le_refl _)
  have hf := Hom.Coord.eventually (fun _ : Unit => b) hc'
    (fun _ => hu'.frame_iff'.mp (hs x))
  filter_upwards [hf,(hh x).eventually_isUnit hhx] with z hz hhz
  intro hn
  exact ⟨hhz,hz.of_same_span (by rw [e z];simpa [Ideal.span_singleton_eq_top] using hn)
    (e z).symm (le_refl _)⟩

lemma down [Smooth f] (sq : IsPullback a p f g)
    (ht : Transverse p (a.lineMap L) (a.rawMap s) (a.rawMap h)) :
    f ⁻¹' range g ⊆ good f s h := by
  rintro x ⟨t,e⟩
  obtain ⟨z,rfl,_⟩ := exists_preimage_of_isPullback sq x t e.symm
  intro hn
  obtain ⟨hu,hc⟩ := ht.simple z (mt (a.isUnit_rawMap s z).mp hn)
  exact ⟨(a.isUnit_rawMap h z).mp hu,coord_down sq.w z hc⟩

lemma spread_open [Smooth f] [IsProper f] (hs : L.Reg s) (hh : (L^2).Reg h)
    (sq : IsPullback a p f g)
    (ht : Transverse p (a.lineMap L) (a.rawMap s) (a.rawMap h)) :
    ∃ U : S.Opens, range g ⊆ U ∧ f ⁻¹' (U : Set S) ⊆ good f s h := by
  refine ⟨⟨(f '' (good f s h)ᶜ)ᶜ,
    (f.isClosedMap _ (open_good hs hh).isClosed_compl).isOpen_compl⟩,?_,?_⟩
  · rintro x hx ⟨z,hz,rfl⟩
    exact hz (down sq ht (show f z ∈ range g from hx))
  · intro x hx
    exact by_contra fun hn => hx ⟨x,hn,rfl⟩

lemma pull_good (ha : L.IsVeryAmple f) (hs : L.Reg s) (hh : (L^2).Reg h)
    (sq : IsPullback a p f g) (hg : f ⁻¹' range g ⊆ good f s h) :
    Transverse p (a.lineMap L) (a.rawMap s) (a.rawMap h) := by
  refine ⟨ha.baseChange sq,hs.pull a,by simpa using hh.pull a,fun z hn => ?_⟩
  have he : f (a z) = g (p z) := congrArg (fun u : Z ⟶ S => u z) sq.w
  obtain ⟨hu,c⟩ := hg (show f (a z) ∈ range g from ⟨p z,he.symm⟩)
    (mt (a.isUnit_rawMap s z).mpr hn)
  exact ⟨hu.map (a.mapOs z),c.baseChange sq⟩

end JSP1045.Prym.Transverse
#print axioms JSP1045.Prym.Transverse.spread_open
