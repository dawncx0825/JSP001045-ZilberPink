import JSP1045.PinkPolarHorizontal

/-! The horizontal covering lifts holomorphic maps holomorphically.
Both Euler elements stay fixed after applying an arbitrary morphism. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel Filter Set Topology PeriodRelations.ZetaDeterminant
open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
open scoped RealApproximation Matrix.Norms.Operator Satin Plot

namespace PolarOrigin
variable {m n : PointedDomain} (O : PolarOrigin m) {q : m.Hom n}
    {Z : Type} [TopologicalSpace Z] [Plots Z]
    {b : Z → m.dom} {z : Z} {x : m.dom}

set_option maxHeartbeats 850000 in
theorem hol_horizontal (hq : q.φ.RQ)
    (hc : ContinuousAt b z) (h : HolAt (q.onDom ∘ b) z)
    (e : ∀ u, O.T (b u) = O.T x) : HolAt b z := by
  obtain ⟨p⟩ := plate_exists m.P.rind_drop.normal m.D.drop.normal m.D.drop.le
  obtain ⟨A⟩ := polar_family (m := m) p
  obtain ⟨D⟩ := polar_charts A
  let F (y : m.dom) := (q.onDom y,O.z (D none) y,fun j k => O.corrected D j k y)
  have hf : HolAt F (b z) :=
    (q.hol _).prodMk ((O.hol_z (D none) _).prodMk
      (regAt_pi.mpr fun j => regAt_pi.mpr fun k => O.hol_corrected D j k _))
  have rr := Reads.identity F (b z)
  have hf' : HolImmersionAt F (b z) := O.immersion_of_reads D hq hf
    (rr.comp regAt_fst) ((rr.comp regAt_snd).comp regAt_fst)
    (fun j k => ((rr.comp regAt_snd).comp regAt_snd).comp (q := fun v => v j k)
      ((regAt_id.apply j).apply k))
  have tau (i) : HolAt ((D i).tau ∘ b) z := by
    obtain ⟨r,hr,eq⟩ := (D i).reads_tau hq (Reads.identity q.onDom (b z))
    exact (hr.comp (f := q.onDom ∘ b) h).congr (eq.comp_tendsto hc)
  have hw (i) : HolAt (O.w (D i) ∘ b) z := by
    apply (regAt_const (c := O.w (D i) x)).congr
    exact .of_forall fun u => by simp only [Function.comp_apply,w,middle,t,e]
  have hz (i) : HolAt (O.z (D i) ∘ b) z := by
    have hW : HolAt (fun u => W ((D i).tau (b u))) z := by
      refine regAt_matrix.mpr fun r j => ?_
      cases j with
      | inl j => exact regAt_matrix.mp (tau i) r j
      | inr j => exact regAt_const
    exact hW.lit_mulVec (hw i)
  have quad (i) : HolAt
      (fun u => thetaQuad ((D i).tau (b u)) (O.w (D i) (b u))) z := by
    change HolAt (fun u => ∑ k : Fin (D i).g, O.w (D i) (b u) (.inl k) * O.z (D i) (b u) k) z
    exact RegAt.sum fun k _ => ((hw i).apply (.inl k)).mul ((hz i).apply k)
  have center (j k) : HolAt (fun u => O.center (b u) j k) z := by
    apply (regAt_const (c := O.center x j k)).congr
    exact .of_forall fun u => by simp only [PolarOrigin.center,t,e]
  have d : HolAt (F ∘ b) z := h.prodMk ((hz none).prodMk
    (regAt_pi.mpr fun j => regAt_pi.mpr fun k =>
      ((center j k).add (quad (some (j,k)))).sub (quad none)))
  obtain ⟨r,hr,er⟩ := hf'.exists_retract
  exact (hr.comp (f := F ∘ b) d).congr (er.comp_tendsto hc)

theorem lift_hol [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (hq : q.φ.RQ) (x : m.dom) {a : Z → n.dom} (ha : ∀ u, HolAt a u) (z : Z)
    (e : q.onDom x = a z) :
    ∃ b : Z → m.dom, (∀ u, HolAt b u) ∧ b z = x ∧ q.onDom ∘ b = a ∧
      (∀ u, O.T (b u) = O.T x) ∧
      ∀ {r : PointedDomain} (R : PolarOrigin r) (f : m.Hom r) (u : Z),
        R.T (f.onDom (b u)) = R.T (f.onDom x) := by
  obtain ⟨b,c,bz,h,t⟩ := O.lift_horizontal hq x
    (continuous_iff_continuousAt.mpr fun u => (ha u).continuousAt) z e
  exact ⟨b,fun u => O.hol_horizontal hq c.continuousAt (h.symm ▸ ha u) t,bz,h,t,
    fun R f u => O.same_T_map R f (t u)⟩

end PolarOrigin
#print axioms PolarOrigin.lift_hol
end JSP1045.PinkBridge
