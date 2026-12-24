import Papers.WP.Proof.Geometry.ActualWeakInwardReflection.WeakRadialReflection

/-! Exact L2 and physical-energy transport for the SAME radial reflection.
The full complex gradients and both metric weights are preserved. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem radialReflection_memLp (lo hi : ℝ) (f : Plane → ℂ)
    (hf : MemLp f 2 (modeCellMeasure lo hi)) :
    MemLp (f ∘ radialReflection) 2 (modeCellMeasure (-hi) (-lo)) := by
  have hm : MeasurePreserving radialReflection (modeCellMeasure (-hi) (-lo))
      (modeCellMeasure lo hi) := by
    simpa only [neg_neg] using radialReflection_cell_measure (-hi) (-lo)
  exact hf.comp_measurePreserving hm

theorem radialReflection_physical_density (ell : ℝ) (gx gy : Plane → ℂ) (p : Plane) :
    cylinderWeakPhysicalDensity ell (fun q => -gx (radialReflection q))
      (gy ∘ radialReflection) p =
      cylinderWeakPhysicalDensity ell gx gy (radialReflection p) := by
  simp only [cylinderWeakPhysicalDensity, radialReflection, Function.comp_apply,
    Real.cosh_neg, norm_neg]

theorem radialReflection_physical_energy_integral (ell lo hi : ℝ) (gx gy : Plane → ℂ)
    (hI : Integrable (cylinderWeakPhysicalDensity ell gx gy) (modeCellMeasure lo hi)) :
    Integrable (cylinderWeakPhysicalDensity ell (fun p => -gx (radialReflection p))
      (gy ∘ radialReflection)) (modeCellMeasure (-hi) (-lo)) ∧
      (∫ p, cylinderWeakPhysicalDensity ell (fun q => -gx (radialReflection q))
        (gy ∘ radialReflection) p ∂modeCellMeasure (-hi) (-lo)) =
      ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂modeCellMeasure lo hi := by
  have hm : MeasurePreserving radialReflection (modeCellMeasure (-hi) (-lo))
      (modeCellMeasure lo hi) := by
    simpa only [neg_neg] using radialReflection_cell_measure (-hi) (-lo)
  have he : cylinderWeakPhysicalDensity ell (fun p => -gx (radialReflection p))
      (gy ∘ radialReflection) = cylinderWeakPhysicalDensity ell gx gy ∘ radialReflection :=
    funext (radialReflection_physical_density ell gx gy)
  rw [he]
  let e : Plane ≃ₜ Plane := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)
  exact ⟨hm.integrable_comp_of_integrable hI, hm.integral_comp e.measurableEmbedding _⟩

end WP.V5.Stage1.FermiCollar
