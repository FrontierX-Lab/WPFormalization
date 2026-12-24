import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneAncestorLowEvent
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeTreeLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneProperLocus

/-! The same two-sided conditional Gaussian law gives the actual proper
plane code whenever its lifetime is drawn from the transient domain. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set Metric MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WP.V5.Brownian.TangentCoding

/-- The joint law of a transient lifetime and its original plane labels. -/
def planeSnakeLifetimeLabelLaw (ν : ProbabilityMeasure PlaneSnakeTransientLifetime) :
    ProbabilityMeasure (PlaneSnakeTransientLifetime × C(ℝ, ℝ)) := by
  let K : Kernel PlaneSnakeTransientLifetime C(ℝ, ℝ) := planeSnakeLabelKernel.comap Subtype.val measurable_subtype_coe
  let _ : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ measurable_subtype_coe
  exact ⟨ν.toMeasure ⊗ₘ K, inferInstance⟩

private def planeSnakeNonnegativeRead (p : PlaneSnakeTransientLifetime × C(ℝ, ℝ)) : NonnegativePlanePaths :=
  (⟨p.1.val.val, p.1.val.property.1⟩, p.2)

private theorem measurable_planeSnakeNonnegativeRead : Measurable planeSnakeNonnegativeRead :=
  (((measurable_subtype_coe.comp measurable_subtype_coe).comp measurable_fst).subtype_mk).prodMk measurable_snd

private theorem planeSnakeLabelKernel_ae_proper (X : PlaneSnakeTransientLifetime) :
    ∀ᵐ Z : C(ℝ, ℝ) ∂planeSnakeLabelKernel X.val, properPlaneCode (planeSnakeNonnegativeRead (X, Z)) := by
  have hAll : ∀ᵐ Z : C(ℝ, ℝ) ∂planeSnakeLabelKernel X.val, ∀ n : ℕ,
      ∃ x : ℝ, 0 ≤ x ∧ Z (planeAncestorRight X.val.val x) < -10 * ((n : ℝ) + 1) := by
    apply ae_all_iff.mpr
    intro n
    simpa only [neg_mul] using planeAncestorLabels_ae_hit_low X (10 * ((n : ℝ) + 1))
  filter_upwards [hAll, planeSnakeLabelKernel_ae_root_label X.val,
    planeSnakeLabelKernel_ae_treeLabels X.val] with Z hLow hRoot hTree
  intro r
  obtain ⟨n, hn⟩ := exists_nat_gt r
  obtain ⟨x, hx, hZ⟩ := hLow n
  let radius : ℝ≥0 := (n : ℝ≥0) + 1
  have hradius : 0 < radius := by dsimp [radius]; positivity
  have hr : r ≤ (radius : ℝ) := by
    push_cast [radius]
    linarith only [hn]
  have hZ' : Z (planeAncestorRight X.val.val x) ≤ -10 * (radius : ℝ) := by
    simpa only [radius, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast] using hZ.le
  have hCut := planeCLG_localization_of_ancestor_label_bounds 0 hx (le_refl x) X.val.val Z X.val.property.1
    X.val.property.2.1 X.property.1 X.property.2 hRoot hTree radius hradius
    ⟨x, ⟨hx, le_rfl⟩, hZ'⟩ ⟨x, ⟨le_rfl, le_rfl⟩, hZ'⟩
  let a := planeAncestorRight X.val.val x
  let b := (0 : ℝ) + planeAncestorLeft X.val.val x
  have hBounded : Bornology.IsBounded (planeEndWindows 0 a b) := (isCompact_Icc.union isCompact_Icc).isBounded
  apply hBounded.subset
  intro t ht
  apply hCut.2.2.2.2.1 t
  change (chainEDistance (planeTreeSame X.val.val) (planeCost Z) t 0).toReal ≤ r at ht
  change (chainEDistance (planeTreeSame X.val.val) (planeCost Z) t 0).toReal ≤ (radius : ℝ)
  exact ht.trans hr

theorem planeSnakeLifetimeLabelLaw_ae_proper (ν : ProbabilityMeasure PlaneSnakeTransientLifetime) :
    ∀ᵐ p ∂(planeSnakeLifetimeLabelLaw ν).toMeasure, properPlaneCode (planeSnakeNonnegativeRead p) := by
  let K : Kernel PlaneSnakeTransientLifetime C(ℝ, ℝ) := planeSnakeLabelKernel.comap Subtype.val measurable_subtype_coe
  let _ : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ measurable_subtype_coe
  change ∀ᵐ p ∂ν.toMeasure ⊗ₘ K, properPlaneCode (planeSnakeNonnegativeRead p)
  have hM : MeasurableSet {p | properPlaneCode (planeSnakeNonnegativeRead p)} :=
    measurable_planeSnakeNonnegativeRead measurableSet_properPlaneCode
  apply (Measure.ae_compProd_iff hM).mpr
  exact ae_of_all _ fun X => planeSnakeLabelKernel_ae_proper X

/-- Read the proper plane source without changing any lifetime–label
marginal. The lifetimes themselves are the single remaining source input. -/
theorem exists_planeSnakeProperLaw (ν : ProbabilityMeasure PlaneSnakeTransientLifetime) :
    ∃ μ : ProbabilityMeasure NonnegativeProperPlanePaths,
      μ.toMeasure.map (fun p => p.val.val) = (planeSnakeLifetimeLabelLaw ν).toMeasure.map
        (fun p => (p.1.val.val, p.2)) := by
  let Q := (planeSnakeLifetimeLabelLaw ν).toMeasure
  obtain ⟨read, hRead, hPaths⟩ := proper_plane_readout_of_ae Q planeSnakeNonnegativeRead
    measurable_planeSnakeNonnegativeRead (planeSnakeLifetimeLabelLaw_ae_proper ν)
  let drop (p : NonnegativeProperPlanePaths) : C(ℝ, ℝ) × C(ℝ, ℝ) := p.val.val
  have hDrop : Measurable drop := measurable_subtype_coe.comp measurable_subtype_coe
  refine ⟨(planeSnakeLifetimeLabelLaw ν).map read, ?_⟩
  change (Q.map read).map drop = _
  rw [Measure.map_map hDrop hRead]
  exact Measure.map_congr hPaths

end WP.V5.Brownian.TangentCoding
