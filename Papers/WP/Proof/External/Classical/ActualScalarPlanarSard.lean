import Papers.WP.Proof.External.Classical.ScalarPlanarSard
import Papers.WP.Proof.External.Classical.ActualScalarSardFlatPlane
import Papers.WP.Proof.External.Classical.ActualScalarSardRegularPlane

/-! Scalar planar Morse–Sard, at exactly the original regularity. -/

noncomputable section
open Set Function MeasureTheory
open scoped ContDiff
set_option autoImplicit false

namespace WP.External.Classical

private theorem scalar_sard_real_product (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (g : (ℝ × ℝ) → ℝ) (hg : ContDiffOn ℝ 2 g U) :
    volume (g '' {x ∈ U | fderiv ℝ g x = 0}) = 0 := by
  let S₀ := {x ∈ U | fderiv ℝ g x = 0 ∧ fderiv ℝ (fderiv ℝ g) x = 0}
  let S₁ := {x ∈ U | fderiv ℝ g x = 0 ∧ fderiv ℝ (fderiv ℝ g) x ≠ 0}
  have hSplit : {x ∈ U | fderiv ℝ g x = 0} = S₀ ∪ S₁ := by
    ext x
    simp only [S₀,S₁,mem_ofPred_eq,mem_union]
    tauto
  rw [hSplit,image_union,measure_union_null_iff]
  exact ⟨scalar_plane_flat_critical_values_null U hU g hg,
    scalar_plane_regular_derivative_critical_values_null U hU g hg⟩

/-- The original scalar planar Sard predicate follows from the flat and
nonflat critical-value estimates in real product coordinates. -/
theorem scalarPlanarSard_actual : ScalarPlanarSard := by
  intro U hU g hg
  let E := Complex.equivRealProdCLM.symm
  let V := E ⁻¹' U
  let G := g ∘ E
  have hV : IsOpen V := hU.preimage E.continuous
  have hG : ContDiffOn ℝ 2 G V := hg.comp E.contDiff.contDiffOn (fun _ hx => hx)
  have hNull := scalar_sard_real_product V hV G hG
  apply measure_mono_null _ hNull
  rintro _ ⟨z,⟨hz,hGc⟩,rfl⟩
  let x := E.symm z
  have hx : E x = z := E.apply_symm_apply z
  have hxV : x ∈ V := by simpa [V,hx] using hz
  have hDiff := (hg.differentiableOn (by simp) z hz).differentiableAt (hU.mem_nhds hz)
  have hD := hDiff.hasFDerivAt.comp x E.hasFDerivAt
  have hDf : HasFDerivAt G (0 : (ℝ × ℝ) →L[ℝ] ℝ) x := by
    simpa only [G,hx,hGc, ContinuousLinearMap.zero_comp] using hD
  exact ⟨x,⟨hxV,hDf.fderiv⟩,congrArg g hx⟩

end WP.External.Classical
