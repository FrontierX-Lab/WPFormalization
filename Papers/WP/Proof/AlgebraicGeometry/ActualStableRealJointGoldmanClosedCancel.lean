import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedWeights

/-! The partition term vanishes for an equivariant measurable primitive. -/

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

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
open Metric Function
namespace Weighted

variable {G : Type} [Group G] {D : Set ℂ} {δ : G → ℂ → ℂ}


open Pieces.Moving Plane Physical.Liouville.Puncture

variable (h : Action D δ) {w : ℂ → ℝ} (hw : Weight D δ w)

variable (ha : ∀ g z, z ∈ D → DifferentiableAt ℂ (δ g) z)
    {b : ℂ → ℂ →L[ℝ] ℝ}
    (he : ∀ g, ∀ᵐ z : ℂ, z ∈ tsupport w → δ g z ∈ tsupport w →
      b z = (b (δ g z)).comp (fderiv ℝ (δ g) z))

include h hw ha he in
theorem Action.transport (hi : Integrable (exterior w b)) (g : G) :
    IntegrableOn (fun z => w (δ g⁻¹ z) * exterior w b z) D ∧
    IntegrableOn (fun z => w z * exterior (w ∘ δ g) b z) D ∧
    (∫ z in D, w (δ g⁻¹ z) * exterior w b z) = ∫ z in D, w z * exterior (w ∘ δ g) b z := by
  let f := fun z => w (δ g⁻¹ z) * exterior w b z
  have hh := h.openSet.measurableSet
  have hs : IntegrableOn f D := by
    obtain ⟨B,hB⟩ := hw.smooth.continuous.norm.bddAbove_range_of_hasCompactSupport hw.compact.norm
    have hc : ContinuousOn (w ∘ δ g⁻¹) D := fun x hx =>
      (hw.smooth.continuous.continuousAt.comp (h.smooth g⁻¹ x hx).continuousAt).continuousWithinAt
    exact hi.integrableOn.bdd_mul (hc.aestronglyMeasurable hh)
      (Eventually.of_forall fun z => hB (mem_range_self (δ g⁻¹ z)))
  have hd (z : ℂ) (hz : z ∈ D) :=
    ((ha g z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt (s := D)
  have heq : (fun z => |(fderiv ℝ (δ g) z).det| • f (δ g z)) =ᵐ[volume.restrict D]
      fun z => w z * exterior (w ∘ δ g) b z := by
    filter_upwards [ae_restrict_mem hh,ae_restrict_of_ae (he g)] with z hz he'
    simp only [f,h.inv g z hz,smul_eq_mul]
    by_cases h₁ : z ∈ tsupport w
    · by_cases h₂ : δ g z ∈ tsupport w
      · rw [exterior_change (ha g z hz) (hw.smooth.differentiable (by simp) _)
          EventuallyEq.rfl (he' h₁ h₂)]
        ring
      have ht : z ∉ tsupport (w ∘ δ g) :=
        notMem_tsupport_iff_eventuallyEq.mpr
          ((notMem_tsupport_iff_eventuallyEq.mp h₂).comp_tendsto
            (h.smooth g z hz).continuousAt)
      simp [exterior_zero h₂,exterior_zero ht]
    · simp [(notMem_tsupport_iff_eventuallyEq.mp h₁).self_of_nhds]
  have hi' := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hh hd
    (h.injective g) (g := f)
  have ht := integral_image_eq_integral_abs_det_fderiv_smul volume hh hd (h.injective g) f
  rw [h.image g] at hi' ht
  exact ⟨hs,(hi'.mp hs).congr heq,ht.trans (integral_congr_ae heq)⟩

include h hw ha he in
theorem Action.cancel (hi : Integrable (exterior w b)) : (∫ z, exterior w b z) = 0 := by
  obtain ⟨S,hS⟩ := h.sums hw _ hw.compact hw.inside
  have ht := h.transport hw ha he hi
  have hz : ∀ z ∉ D, exterior w b z = 0 := fun _ hz =>
    exterior_zero (fun h => hz (hw.inside h)) _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hL (z : ℂ) : exterior w b z = ∑ g ∈ S, w (δ g⁻¹ z) * exterior w b z := by
    rw [← Finset.sum_mul]
    by_cases h₀ : z ∈ tsupport w
    · rw [(hS z h₀).self_of_nhds.2,one_mul]
    simp [exterior_zero h₀]
  have hR (z : ℂ) : ∑ g ∈ S, w z * exterior (w ∘ δ g) b z = 0 := by
    rw [← Finset.mul_sum]
    by_cases h₀ : z ∈ tsupport w
    · rw [h.exterior_sum hw b (hw.inside h₀) ((hS z h₀).mono (fun _ hy => hy.1)),mul_zero]
    simp [(notMem_tsupport_iff_eventuallyEq.mp h₀).self_of_nhds]
  calc
    _ = ∫ z in D, ∑ g ∈ S, w (δ g⁻¹ z) * exterior w b z := integral_congr_ae
      (Eventually.of_forall hL)
    _ = ∫ z in D, ∑ g ∈ S, w z * exterior (w ∘ δ g) b z := by
      rw [integral_finsetSum _ (fun g _ => (ht g).1),
        integral_finsetSum _ (fun g _ => (ht g).2.1)]
      exact Finset.sum_congr rfl fun g _ => (ht g).2.2
    _ = 0 := by simp [hR]

end Weighted
end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
