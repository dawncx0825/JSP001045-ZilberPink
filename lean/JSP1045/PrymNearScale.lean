import JSP1045.PrymUnitChart

/-! Rescaling both branches by a varying unit while preserving
all parameter coordinates. -/
noncomputable section
namespace JSP1045.Prym.Near
open Filter Topology Function
open OAI.NumberTheory.Transcendence Analytic

variable {ι : Type} [Fintype ι]

private theorem scaled {w : (ι → ℂ) × (ℂ × ℂ) → ℂ} {x : (ι → ℂ) × (ℂ × ℂ)}
    (h : HolAt w x) (hn : w x ≠ 0) (hx : x.2 = 0) :
    HolIsoAt (fun z => (z.1,w z • z.2)) x := by
  refine .of_fderiv_bijective (regAt_fst.prodMk (h.smul regAt_snd)) ?_
  let a := h.analyticAt.differentiableAt
  have b := differentiableAt_snd (𝕜 := ℂ) (p := x)
  have c := differentiableAt_fst (𝕜 := ℂ) (p := x)
  have m : DifferentiableAt ℂ (fun z => w z • z.2) x := a.smul b
  rw [c.fderiv_prodMk m,fderiv_fun_smul a b,hx,fderiv_fst,fderiv_snd]
  let inv := fun z : (ι → ℂ) × (ℂ × ℂ) => (z.1,(w x)⁻¹ • z.2)
  apply bijective_iff_has_inverse.mpr
  refine ⟨inv,fun z => ?_,fun z => ?_⟩ <;> simp [inv,hn]

variable {X B : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace B] [Plots B]
    {a : X → B} {e : X → ℂ × ℂ} {x : X} {w : X → ℂ}

theorem scale_iso (f : B → ι → ℂ) (hf : HolIsoAt f (a x))
    (h : HolIsoAt (fun z => (a z,e z)) x) (hx : e x = 0)
    (hw : HolAt w x) (hn : w x ≠ 0) :
    HolIsoAt (fun z => (a z,w z • e z)) x := by
  let u := fun z => (f (a z),e z)
  have hu : HolIsoAt u x := (hf.prodMap (HolIsoAt.id (x := e x))).comp (f := fun z => (a z,e z)) (x := x) h
  obtain ⟨g,hg,le,_⟩ := hu.exists_symm
  have gx : g (u x) = x := le.self_of_nhds
  have v : HolAt (w ∘ g) (u x) := (show HolAt w (g (u x)) by rwa [gx]).comp hg.holAt
  have nv : (w ∘ g) (u x) ≠ 0 := by rw [comp_apply,gx];exact hn
  have c : HolAt (fun z => (a z,w z • e z)) x :=
    h.holAt.fst.prodMk (hw.smul h.holAt.snd)
  apply ((hf.prodMap (HolIsoAt.id (x := w x • e x))).postcomp_iff (f := fun z => (a z,w z • e z)) (x := x) c.continuousAt).mp
  apply ((scaled v nv hx).comp hu).congr
  filter_upwards [le] with y hy
  change g (u y) = y at hy
  change (f (a y),w (g (u y)) • e y) = (f (a y),w y • e y)
  rw [hy]

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.scale_iso
