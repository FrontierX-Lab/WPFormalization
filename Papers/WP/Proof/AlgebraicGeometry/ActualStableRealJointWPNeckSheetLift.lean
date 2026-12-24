import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSheetDomain

/-! An analytic lift of the opened strip, continuous on both sides of each cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ
local notation "op" => oldPoint Γ ∘ π₀

theorem sheet_lift {R : ℝ} (hr : 0 < R) (B : ℂ → FilledPoint Γ)
    (hb : ∀ z ∈ halfSheet R, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ B z)
    (ho : ∀ z ∈ halfSheet R, B z ∈ range (oldPoint Γ)) :
    ∃ H : ℂ → ℍ, ContinuousOn H (halfSheet R) ∧
      (∀ z ∈ halfSheet R, B z = (op) (H z)) ∧
      ∀ z : ℂ, 0 < z.re → z.re < R → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H z := by
  classical
  let D := halfSheet R
  let W := (oldInclusionPartial Γ).symm ∘ B
  have hw (z : ℂ) (hz : z ∈ D) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ W z := by
    obtain ⟨p,hp⟩ := ho z hz
    exact ((unfill_analytic Γ p).of_le (by simp)).comp_of_eq (hb z hz) hp.symm
  have hc := OrbitSurface.projection_isCoveringMap Γ
  have hw' : ContinuousOn W D := fun z hz => (hw z hz).continuousAt.continuousWithinAt
  let w := (R/2 : ℂ)
  have h₀ : 0 < w.re := by simp [w,hr]
  have h₁ : w.re < R := by simp [w,hr]
  let P := fun t : unitInterval × D => (1 - t.1.val) • w + t.1.val • t.2.val
  have hp : Continuous P := by unfold P; fun_prop
  let A : C(unitInterval × D, OrbitSurface Γ) :=
    ⟨W ∘ P,hw'.comp_continuous hp fun t => strip_star t.2.property h₀ h₁ t.1.property⟩
  obtain ⟨v,hv⟩ := OrbitSurface.projection_surjective Γ (W w)
  let b : C(D, ℍ) := ⟨fun _ => v,continuous_const⟩
  have ha : ∀ z : D, A (0,z) = π₀ (b z) := by
    intro z
    change W (P (0,z)) = π₀ v
    simp [P,hv]
  let U := hc.liftHomotopy A b ha
  let H := fun z => if h : z ∈ D then U (1,⟨z,h⟩) else v
  have he (z) (hz : z ∈ D) : π₀ (H z) = W z := by
    rw [show H z = U (1,⟨z,hz⟩) from dite_eq_left hz]
    have h : π₀ (U (1,⟨z,hz⟩)) = W (P (1,⟨z,hz⟩)) :=
      congrFun (hc.liftHomotopy_lifts A b ha) _
    simpa [P] using h
  have hC : ContinuousOn H D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hf : D.domRestrict H = fun z => U (1,z) := funext fun z => dite_eq_left z.property
    rw [hf]
    exact U.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨H,hC,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp'⟩ := ho z hz
    simp only [Function.comp_apply,he z hz,W,← hp',oldPartial_symm_oldPoint]
  intro z hz hz'
  have hd : D ∈ 𝓝 z := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (Ioo_mem_nhds hz hz')] with y hy
    exact strip_interior hy.1 hy.2
  let f := OrbitSurface.localInverse Γ (H z)
  have hs : π₀ (H z) ∈ f.source :=
    hc.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have ht : H z ∈ f.target := hc.isLocalHomeomorph.self_mem_localInverseAt_target
  have h := OrbitSurface.analyticAt_localInverse Γ (H z) hs
  have hu := strip_interior hz hz'
  apply ((h.of_le (by simp)).comp_of_eq (hw z hu) (he z hu).symm).congr_of_eventuallyEq
  filter_upwards [hd,(hC.continuousAt hd).eventually (f.open_target.mem_nhds ht)] with w hw'' hm
  change H w = f (W w)
  rw [← he w hw'']
  have hi := f.right_inv hm
  rw [show f.symm = π₀ from OrbitSurface.localInverse_symm Γ (H z)] at hi
  exact hi.symm


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
