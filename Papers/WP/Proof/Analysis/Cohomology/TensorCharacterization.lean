import Papers.WP.Proof.Analysis.Cohomology.GlobalTensors
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Characterization of the atlas construction by actual global tensor fields
whose genuine chart pullbacks are smooth. This proves that the representation
does not restrict the class of smooth forms on the original projective line. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveDeRham
open ProjectiveNodal SmoothForms FubiniStudy Filter Set
open scoped ContDiff Topology Manifold

theorem patch_chart_derivative_identity (i : Bool) (z : ℂ) :
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z).comp
      (mvfderiv projectiveRealModel (lineChart i) (pointPatch i z)) =
        ContinuousLinearMap.id ℝ (TangentSpace projectiveRealModel (pointPatch i z)) := by
  have h : (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z).toLinearMap.comp
      (mvfderiv projectiveRealModel (lineChart i) (pointPatch i z)).toLinearMap =
        LinearMap.id := (LinearMap.comp_eq_id_comm (R := ℝ) (M := ℂ)).mp
    (congrArg ContinuousLinearMap.toLinearMap (chart_patch_derivative_identity i z))
  ext v
  exact congrArg (fun L : ℂ →ₗ[ℝ] ℂ => L v) h

abbrev TensorField (n : ℕ) :=
  (p : PLine) → TangentSpace projectiveRealModel p [⋀^Fin n]→L[ℝ] ℂ

def tensorFieldPullback {n : ℕ} (t : TensorField n) (i : Bool) (z : ℂ) :
    ℂ [⋀^Fin n]→L[ℝ] ℂ :=
  (t (pointPatch i z)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z)

/-- Actual fields of alternating tangent tensors, smooth in the genuine atlas. -/
def smoothTensorFields (n : ℕ) : Submodule ℝ (TensorField n) where
  carrier := {t | ∀ i : Bool, ContDiff ℝ ∞ (tensorFieldPullback t i)}
  zero_mem' := by
    intro i
    have he : tensorFieldPullback (0 : TensorField n) i = 0 := by
      funext z
      exact _root_.map_zero (ContinuousAlternatingMap.compContinuousLinearMapCLM _)
    rw [he]
    exact contDiff_const
  add_mem' := by
    intro t u ht hu i
    have he : tensorFieldPullback (t + u) i = tensorFieldPullback t i + tensorFieldPullback u i := by
      funext z
      exact _root_.map_add (ContinuousAlternatingMap.compContinuousLinearMapCLM _) _ _
    rw [he]
    exact (ht i).add (hu i)
  smul_mem' := by
    intro r t ht i
    have he : tensorFieldPullback (r • t) i = r • tensorFieldPullback t i := by
      funext z
      exact _root_.map_smul (ContinuousAlternatingMap.compContinuousLinearMapCLM
        (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z)) r (t (pointPatch i z))
    rw [he]
    exact (ht i).const_smul r

theorem tensorFieldPullback_compatible {n : ℕ} (t : TensorField n) (i j : Bool) (z : ℂ)
    (hz : z ∈ lineOverlap i j) :
    tensorFieldPullback t i z = transitionPullback n i j (tensorFieldPullback t j) z := by
  let p := pointPatch i z
  have hi : p ∈ (lineChart i).source := pointPatch_mem_lineChart i z
  have hj : p ∈ (lineChart j).source := by
    have hs : z ∈ ((lineChart i).symm.trans (lineChart j)).source := by
      rwa [lineChart_transition_source]
    exact hs.2
  have hzi : lineChart i p = z := lineChart_pointPatch i z
  have ht : lineTransition i j z = lineChart j p := by
    rw [← hzi]
    exact (chart_coordinate_change i j p hi hj).symm
  have hpj : pointPatch j (lineChart j p) = p := (lineChart j).left_inv hj
  have hji := patch_chart_derivative_identity j (lineChart j p)
  rw [hpj] at hji
  have hdi := chart_patch_derivative_identity i z
  have hdt := chart_derivative_transition i j p hi hj
  rw [hzi] at hdt
  unfold tensorFieldPullback transitionPullback
  rw [ht]
  dsimp only
  rw [hpj]
  apply ContinuousAlternatingMap.ext
  intro v
  apply congrArg (t p)
  funext k
  have hv := congrArg (fun L => L
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z (v k))) hji
  rw [hdt] at hv
  change mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch j) (lineChart j p)
    (fderiv ℝ (lineTransition i j) z
      (mvfderiv projectiveRealModel (lineChart i) p
        (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z (v k)))) = _ at hv
  have he := congrArg (fun L : ℂ →L[ℝ] ℂ => L (v k)) hdi
  change mvfderiv projectiveRealModel (lineChart i) p
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z (v k)) = v k at he
  rw [he] at hv
  exact hv.symm

/-- Every actual smooth tensor field produces compatible smooth chart forms. -/
def atlasFromTensor {n : ℕ} (t : smoothTensorFields n) : atlasForms n :=
  ⟨fun i => ⟨tensorFieldPullback t.val i, t.property i⟩,
    tensorFieldPullback_compatible t.val⟩

theorem globalTensor_atlasFromTensor {n : ℕ} (t : smoothTensorFields n) :
    globalTensor (atlasFromTensor t) = t.val := by
  funext p
  let i := preferredChart p
  have hp := preferredChart_mem p
  have he : pointPatch i (lineChart i p) = p := (lineChart i).left_inv hp
  have hd := patch_chart_derivative_identity i (lineChart i p)
  rw [he] at hd
  change ((t.val (pointPatch i (lineChart i p))).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) (lineChart i p))).compContinuousLinearMap
      (mvfderiv projectiveRealModel (lineChart i) p) = t.val p
  rw [he]
  apply ContinuousAlternatingMap.ext
  intro v
  apply congrArg (t.val p)
  funext k
  exact congrArg (fun L => L (v k)) hd

/-- Exact characterization by smooth pullbacks, with no additional gluing
assumptions on the actual field. -/
theorem globalTensor_range_iff {n : ℕ} (t : TensorField n) :
    (∃ w : atlasForms n, globalTensor w = t) ↔
      ∀ i : Bool, ContDiff ℝ ∞ (tensorFieldPullback t i) := by
  constructor
  · rintro ⟨w, rfl⟩ i
    exact globalTensorPatchPullback_smooth w i
  · intro h
    exact ⟨atlasFromTensor ⟨t, h⟩, globalTensor_atlasFromTensor ⟨t, h⟩⟩

end WP.Geometry.ProjectiveDeRham
