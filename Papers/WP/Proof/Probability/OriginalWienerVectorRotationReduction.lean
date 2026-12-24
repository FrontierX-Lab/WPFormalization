import Papers.WP.Proof.Probability.OriginalWienerVectorBridge
import Papers.WP.Proof.Probability.GaussianRadialWiener

/-! Reduction from isotropy of the original coordinate Wiener path law
to isotropy of the entire centered residual and the conditional radial
window given its terminal vector. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WithLp
open scoped NNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev P := radialWienerCoordinatesLaw

/-- Apply the same spatial isometry at each observation time. -/
def rotateWienerCoordinatePaths {K : Type*} [TopologicalSpace K]
    (e : R3 ≃ₗᵢ[ℝ] R3) (B : Fin 3 → C(K,ℝ)) : Fin 3 → C(K,ℝ) :=
  fun i => ⟨fun t => (EuclideanSpace.proj i) (e (toLp 2 (fun j => B j t))),
    (EuclideanSpace.proj i).continuous.comp (e.continuous.comp
      ((PiLp.continuous_toLp _ _).comp (continuous_pi fun j => (B j).continuous)))⟩

theorem measurable_rotateWienerCoordinatePaths {K : Type*} [TopologicalSpace K]
    [SecondCountableTopology K] [LocallyCompactSpace K]
    (e : R3 ≃ₗᵢ[ℝ] R3) :
    Measurable (rotateWienerCoordinatePaths (K := K) e) := by
  apply measurable_pi_iff.mpr
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun B : Fin 3 → C(K,ℝ) =>
    (EuclideanSpace.proj i) (e (toLp 2 (fun j => B j t))))
  exact (EuclideanSpace.proj i).continuous.measurable.comp (e.continuous.measurable.comp
    ((PiLp.continuous_toLp _ _).measurable.comp
      (measurable_pi_iff.mpr fun j => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply j))))

private def coordinatePathVector {K : Type*} [TopologicalSpace K]
    (B : Fin 3 → C(K,ℝ)) (t : K) : R3 :=
  toLp 2 (fun j => B j t)

private theorem coordinatePathVector_rotate {K : Type*} [TopologicalSpace K]
    (e : R3 ≃ₗᵢ[ℝ] R3) (B : Fin 3 → C(K,ℝ)) (t : K) :
    coordinatePathVector (rotateWienerCoordinatePaths e B) t = e (coordinatePathVector B t) := by
  ext i
  rfl

private theorem coordinatePathVector_bridge (T : ℝ≥0) (B : RadialWienerCoordinates) (t : Iic T) :
    coordinatePathVector (wienerVectorBridge T B) t =
      coordinatePathVector B t.val - ((t.val:ℝ)/(T:ℝ)) • coordinatePathVector B T := by
  ext i
  rfl

/-- Subtracting the actual endpoint line commutes pointwise with rotation. -/
theorem rotateWienerCoordinatePaths_comp_vectorBridge (T : ℝ≥0) (e : R3 ≃ₗᵢ[ℝ] R3) :
    rotateWienerCoordinatePaths e ∘ wienerVectorBridge T =
      wienerVectorBridge T ∘ rotateWienerCoordinatePaths e := by
  funext B i
  apply ContinuousMap.ext
  intro t
  have h : coordinatePathVector (rotateWienerCoordinatePaths e (wienerVectorBridge T B)) t =
      coordinatePathVector (wienerVectorBridge T (rotateWienerCoordinatePaths e B)) t := by
    rw [coordinatePathVector_rotate, coordinatePathVector_bridge, coordinatePathVector_bridge,
      coordinatePathVector_rotate, coordinatePathVector_rotate, e.map_sub, e.map_smul]
  exact congrArg (fun u : R3 => u i) h

/-- The original full compact residual is isotropic once the original
vector Wiener paths are shown isotropic. -/
theorem original_wienerVectorBridge_rotation_of_wiener_rotation
    (T : ℝ≥0) (e : R3 ≃ₗᵢ[ℝ] R3)
    (hW : P.map (rotateWienerCoordinatePaths e) = P) :
    (P.map (wienerVectorBridge T)).map (rotateWienerCoordinatePaths e) =
      P.map (wienerVectorBridge T) := by
  let _ : CompactSpace (Iic T) := compact_wienerTime T
  rw [Measure.map_map (measurable_rotateWienerCoordinatePaths e) (measurable_wienerVectorBridge T),
    rotateWienerCoordinatePaths_comp_vectorBridge,
    ← Measure.map_map (measurable_wienerVectorBridge T) (measurable_rotateWienerCoordinatePaths e), hW]

/-- Entire compact radial window reconstructed at a fixed physical
terminal vector. This uses the independent original vector residual. -/
def wienerRadialWindowGivenVector (T : ℝ≥0) (v : R3) : Measure C(Iic T,ℝ) :=
  (P.map (wienerVectorBridge T)).map
    (fun G => reconstructWienerRadius T (ofLp v,G))

private theorem reconstructWienerRadius_at_vector
    (T : ℝ≥0) (v : R3) (G : VectorBridgeCoordinates T) (t : Iic T) :
    reconstructWienerRadius T (ofLp v,G) t =
      ‖coordinatePathVector G t + ((t.val:ℝ)/(T:ℝ)) • v‖ := by
  congr 1

/-- The entire radial readout is unchanged when the terminal vector and
the residual are rotated together. -/
theorem reconstructWienerRadius_rotate_vector
    (T : ℝ≥0) (e : R3 ≃ₗᵢ[ℝ] R3) (v : R3) (G : VectorBridgeCoordinates T) :
    reconstructWienerRadius T (ofLp (e v),rotateWienerCoordinatePaths e G) =
      reconstructWienerRadius T (ofLp v,G) := by
  apply ContinuousMap.ext
  intro t
  rw [reconstructWienerRadius_at_vector,reconstructWienerRadius_at_vector,
    coordinatePathVector_rotate,← e.map_smul,← e.map_add,e.norm_map]

/-- At any two terminal vectors related by a spatial isometry the full
conditional radial window laws agree. -/
theorem wienerRadialWindowGivenVector_rotate
    (T : ℝ≥0) (e : R3 ≃ₗᵢ[ℝ] R3) (v : R3)
    (hR : (P.map (wienerVectorBridge T)).map (rotateWienerCoordinatePaths e) =
      P.map (wienerVectorBridge T)) :
    wienerRadialWindowGivenVector T (e v) = wienerRadialWindowGivenVector T v := by
  let _ : CompactSpace (Iic T) := compact_wienerTime T
  let F (w : R3) (G : VectorBridgeCoordinates T) := reconstructWienerRadius T (ofLp w,G)
  have hF (w : R3) : Measurable (F w) :=
    (measurable_reconstructWienerRadius T).comp (measurable_const.prodMk measurable_id)
  have hEq : F (e v) ∘ rotateWienerCoordinatePaths e = F v :=
    funext (reconstructWienerRadius_rotate_vector T e v)
  unfold wienerRadialWindowGivenVector
  calc
    (P.map (wienerVectorBridge T)).map (F (e v)) =
        ((P.map (wienerVectorBridge T)).map (rotateWienerCoordinatePaths e)).map (F (e v)) :=
      congrArg (Measure.map (F (e v))) hR.symm
    _ = (P.map (wienerVectorBridge T)).map (F v) := by
      rw [Measure.map_map (hF _) (measurable_rotateWienerCoordinatePaths e),hEq]

end WP.Probability.Wiener
