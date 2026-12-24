import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSheetLift

/-! A holomorphic map from an unmarked disk lifts to the upper half-plane. -/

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

theorem plain_lift {R : ℝ} {w : ℂ} (hr : 0 < R) (B : ℂ → FilledPoint Γ)
    (hb : ∀ z ∈ ball w R, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ B z)
    (ho : ∀ z ∈ ball w R, B z ∈ range (oldPoint Γ)) :
    ∃ H : ℂ → ℍ, ∀ z ∈ ball w R, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H z ∧ B z = (op) (H z) := by
  classical
  let D := ball w R
  let W := (oldInclusionPartial Γ).symm ∘ B
  have hw (z : ℂ) (hz : z ∈ D) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ W z := by
    obtain ⟨p,hp⟩ := ho z hz
    exact ((unfill_analytic Γ p).of_le (by simp)).comp_of_eq (hb z hz) hp.symm
  have hc := OrbitSurface.projection_isCoveringMap Γ
  have hw' : ContinuousOn W D := fun z hz => (hw z hz).continuousAt.continuousWithinAt
  have h₀ : w ∈ D := mem_ball_self hr
  let P := fun t : unitInterval × D => (1 - t.1.val) • w + t.1.val • t.2.val
  have hp : Continuous P := by unfold P; fun_prop
  let A : C(unitInterval × D, OrbitSurface Γ) :=
    ⟨W ∘ P,hw'.comp_continuous hp fun t => (convex_ball w R) h₀ t.2.property
      (sub_nonneg.mpr t.1.property.2) t.1.property.1 (sub_add_cancel _ _)⟩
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
  refine ⟨H,fun z hz => ⟨?_,?_⟩⟩
  · have hd : D ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    let f := OrbitSurface.localInverse Γ (H z)
    have hs : π₀ (H z) ∈ f.source :=
      hc.isLocalHomeomorph.apply_self_mem_localInverseAt_source
    have ht : H z ∈ f.target := hc.isLocalHomeomorph.self_mem_localInverseAt_target
    have h := OrbitSurface.analyticAt_localInverse Γ (H z) hs
    apply ((h.of_le (by simp)).comp_of_eq (hw z hz) (he z hz).symm).congr_of_eventuallyEq
    filter_upwards [hd,(hC.continuousAt hd).eventually (f.open_target.mem_nhds ht)] with w hw'' hm
    change H w = f (W w)
    rw [← he w hw'']
    have hi := f.right_inv hm
    rw [show f.symm = π₀ from OrbitSurface.localInverse_symm Γ (H z)] at hi
    exact hi.symm
  obtain ⟨p,hp'⟩ := ho z hz
  simp only [Function.comp_apply,he z hz,W,← hp',oldPartial_symm_oldPoint]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
