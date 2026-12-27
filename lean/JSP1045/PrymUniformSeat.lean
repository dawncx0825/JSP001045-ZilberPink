/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/GrowthData/UniformDisk.lean
Changes for JSP1045. Work over every coordinate center of the
induction chart with no ambient Jacobi presentation.
-/
import JSP1045.PrymDiskChart
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.LocalInverse

noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Disk
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport GrowthData AG
open Filter _root_.Topology Set
variable {S : Hall} (b : CurveInduction S) [Fintype b.ι]

def plane (x : b.Y.Pt) := x ∘ splice b.ξ b.t
def locate (x : b.Y.Pt) (w : Option b.ι → ℂ) := tap (H := b.Y.H) (plane b) x w
def works (x : b.Y.Pt) (w : Option b.ι → ℂ) :=
  Picks b.Y.H (plane b) x w (locate b x w)

lemma iso_plane (x : b.Y.Pt) : HolIsoAt (plane b) x := b.chart.iso x

lemma plane_sa {K : Set ℝ} : SA K (plane b) :=
  SA.pi fun _ => air_iff.mp SA.self _

lemma locate_sa {K : Set ℝ} : SA K (Function.uncurry (locate b)) :=
  tap_sa (H := b.Y.H) (plane_sa b)

lemma works_sa {K : Set ℝ} : SA K (Function.uncurry (works b)) :=
  (picks_sa (H := b.Y.H) (plane_sa b)).comp (SA.self.prod_mk (locate_sa b))

lemma works_near (x : b.Y.Pt) :
    ∀ᶠ p : b.Y.Pt × (Option b.ι → ℂ) in 𝓝 (x,plane b x), works b p.1 p.2 :=
  ((picks_self (H := b.Y.H) (iso_plane b x)).near (iso_plane b _)).2

lemma locate_center (x : b.Y.Pt) : locate b x (plane b x) = x :=
  (picks_self (H := b.Y.H) (iso_plane b x)).tap_eq

lemma locate_hol {x : b.Y.Pt} {w : Option b.ι → ℂ} (h : works b x w) :
    HolAt (Function.uncurry (locate b)) (x,w) := (Picks.near h (iso_plane b _)).1

lemma plane_cont : Continuous (plane b) := continuous_pi fun _ => Sol.continuous_apply _

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.works_near
#print axioms JSP1045.Prym.Disk.works_sa
