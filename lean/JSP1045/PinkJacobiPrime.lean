import JSP1045.PinkJacobiPath
import JSP1045.PinkGrowthMap
import JSP1045.PinkGrowthContinuity
import JSP1045.PinkPolarModel

/-! The pure-quotient part of the simultaneous dimension bound. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink AG Pink Pink.PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups QGrp Hodge Analytic Set
open JSP1045.Jacobi PolarOrigin JSP1045.PinkGrowth
namespace JacobiData

variable {m n : PointedDomain} (a : JacobiData m)
    {D : Reduction m.dom} {K : m.Level} {M : ℝ}
    {N : a.base.Level} (p : MappedLine a.base N)
    (F : FormSystem p.line p.group)

abbrev origin (p : MappedLine a.base N) := p.f.onDom ∘ a.q.onDom

theorem prime_control (d : a.Descent D K M)
    (ar : ∀ g ∈ m.Gamma K, a.q.φ g ∈ a.base.Gamma N) :
    ControlData D (coeff F ∘ a.origin p) (fun _ => 1) := by
  refine ⟨fun _ => zero_lt_one,fun x _ _ => ?_,?_,fun x => ?_⟩
  · obtain ⟨g,hg,e⟩ := d.move x
    let u : p.target.moves := ⟨_,p.f.moves (a.q.moves (m.Gamma_moves K hg))⟩
    have hu : u ∈ p.group := p.arith _ (ar g hg)
    have k : a.origin p (D.fold x) = u • a.origin p x := by
      simp only [origin,Function.comp_apply,e,a.q.act (m.Gamma_moves K hg),
        p.f.act (a.q.moves (m.Gamma_moves K hg))]
      rfl
    obtain ⟨c,b,v⟩ := coeff_inv F u hu (a.origin p x)
    rw [← k] at v
    exact ⟨c,b,by simp only [weighted,Function.comp_apply,Complex.ofReal_one,one_smul]; exact v⟩
  · obtain ⟨B,h⟩ := p.read_lift a.red M
    refine ⟨max 1 B,le_max_left _ _,fun x _ ne => ?_⟩
    obtain ⟨u,⟨H,E,hH,hE,g,br,day,hb,eb,rfl⟩,eq⟩ := d.project x ne
    obtain ⟨r,t⟩ := h hH hE br day hb eb g
    apply Travel.comp (w := fun _ => 1)
    refine coeff_travel F r (fun z hz => ?_) (le_max_left _ _) (le_max_right _ _)
    change r.l z • p.target.pt = p.f.onDom (a.q.onDom (D.horiz x z))
    rw [eq z hz,t,p.at_origin]
  · refine ⟨1,le_rfl,.of_forall fun y => ?_⟩
    refine Travel.of_const _ _ (x := y) (fun z => ?_) (fun z => rfl)
    simp only [Function.comp_apply,origin,d.vert,sink,spike_pure a.pure _ (a.O.needle_mem _)]

theorem prime_display (d : a.Descent D K M)
    (ar : ∀ g ∈ m.Gamma K, a.q.φ g ∈ a.base.Gamma N)
    (w : ProperSystem F) : Nonempty (Display D (w.eval ∘ a.origin p)) := by
  letI := Fintype.ofFinite F.J
  have hol (x) : HolAt (F.map ∘ a.origin p) x :=
    (w.imm _).holAt.comp ((p.f.hol _).comp (a.q.hol x))
  refine ⟨⟨_,Subtype.val,imm_val,Presentation.cp (a.prime_control p F d ar) hol ?_ ?_⟩⟩
  · intro x
    obtain ⟨j,n⟩ := w.nz (a.origin p x)
    exact coeff_rep F n
  · simp only [weighted,Complex.ofReal_one,one_smul]
    exact (coeff_continuous (l := p.data) F).comp (p.f.cont.comp a.q.cont)

theorem pure_display (d : a.Descent D K M)
    (ar : ∀ g ∈ m.Gamma K, a.q.φ g ∈ a.base.Gamma N)
    (P : PureModel n) (j : a.base.Hom n)
    (t : ∀ g ∈ a.base.Gamma N, j.φ g ∈ n.Gamma P.K) :
    Nonempty (Display D (P.eval ∘ j.onDom ∘ a.q.onDom)) := by
  have e (i : P.I) : Nonempty (Display D
      ((P.proper i).eval ∘ (P.r i).atPt ∘ j.onDom ∘ a.q.onDom)) := by
    let r := P.r i
    let b := r.a.f.comp j
    let c := r.data.directStage.move (b.onDom a.base.pt)
    let l : MappedLine a.base N :=
      ⟨r.a.target,r.data,b,c,r.data.directStage.move_o _,r.level,
        fun g hg => P.h i _ (t _ hg),r.lamp (P.n i)⟩
    exact a.prime_display l (P.F i) d ar (P.proper i)
  exact ⟨Display.pi (fun i => (e i).some)⟩

end JacobiData
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.JacobiData.prime_control
#print axioms JSP1045.PinkBridge.JacobiData.pure_display
