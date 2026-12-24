import Papers.WP.Proof.Topology.Clutching.PuncturedLoopClassification
import Papers.WP.Proof.Topology.Clutching.HyperplaneFrameInvariance

noncomputable section
namespace WP.ComplexPhaseHomotopy
open WP.CircleLift WP.Geometry WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open WP.Geometry.MarkedFrameInvariance WP.Geometry.HyperplaneFrameInvariance
open WP.Geometry.MarkedClutching Set Topology Bundle
open scoped unitInterval

/-- The actual nonzero complex overlap function gives a based punctured-plane loop by
dividing by its value at the starting point, before any projection to the unit circle. -/
def normalizedComplexLoop (f : C(Circle,ℂ)) (hf : ∀ z,f z ≠ 0) : Path nonzeroOne nonzeroOne where
  toFun t := ⟨f (turnLoop 1 t) / f 1,div_ne_zero (hf _) (hf 1)⟩
  continuous_toFun := ((f.continuous.comp (turnLoop 1).continuous).div continuous_const
    (fun _ => hf 1)).subtype_mk _
  source' := by apply Subtype.ext; change f (turnLoop 1 0)/f 1=1; rw [Path.source,div_self (hf 1)]
  target' := by apply Subtype.ext; change f (turnLoop 1 1)/f 1=1; rw [Path.target,div_self (hf 1)]

theorem phaseLoop_normalizedComplexLoop (f : C(Circle,ℂ)) (hf : ∀ z,f z ≠ 0) :
    phaseLoop (normalizedComplexLoop f hf) = normalizedLoop (phaseMap f hf) := by
  apply Path.ext
  funext t
  exact phase_div (f (turnLoop 1 t)) (f 1) (hf _) (hf 1)

theorem normalizedComplexLoop_phase_homotopic (f : C(Circle,ℂ)) (hf : ∀ z,f z ≠ 0) :
    (normalizedComplexLoop f hf).Homotopic (includeLoop (normalizedLoop (phaseMap f hf))) := by
  have h : (normalizedComplexLoop f hf).Homotopic
      (includeLoop (phaseLoop (normalizedComplexLoop f hf))) := ⟨radialLoopHomotopy _⟩
  rwa [phaseLoop_normalizedComplexLoop] at h

theorem puncturedWinding_normalizedComplexLoop (f : C(Circle,ℂ)) (hf : ∀ z,f z ≠ 0) :
    puncturedWinding (normalizedComplexLoop f hf) = winding (normalizedLoop (phaseMap f hf)) := by
  rw [puncturedWinding,phaseLoop_normalizedComplexLoop]

def hyperplaneComplexClutchingLoop
    (τ₀ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch false z))
    (τ₁ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z,τ₀ z⟩ : HyperplaneTotal)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z,τ₁ z⟩ : HyperplaneTotal)))
    (n₀ : ∀ z,τ₀ z≠0) (n₁ : ∀ z,τ₁ z≠0) : Path nonzeroOne nonzeroOne :=
  normalizedComplexLoop ⟨hyperplaneLocalFrameTransition τ₀ τ₁,
    hyperplaneLocalFrameTransition_continuous τ₀ τ₁ h₀ h₁ n₀⟩
      (hyperplaneLocalFrameTransition_ne_zero τ₀ τ₁ n₀ n₁)

theorem hyperplaneComplexClutching_winding
    (τ₀ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch false z))
    (τ₁ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z,τ₀ z⟩ : HyperplaneTotal)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z,τ₁ z⟩ : HyperplaneTotal)))
    (n₀ : ∀ z,τ₀ z≠0) (n₁ : ∀ z,τ₁ z≠0) :
    puncturedWinding (hyperplaneComplexClutchingLoop τ₀ τ₁ h₀ h₁ n₀ n₁) = 1 := by
  unfold hyperplaneComplexClutchingLoop
  rw [puncturedWinding_normalizedComplexLoop]
  exact (winding_hyperplaneLocalFrameBoundaryMap 0 τ₀ τ₁ h₀ h₁ n₀ n₁).trans (frame_winding 0)

/-- The original complex O(1) overlap scalar, not merely its chosen unit phase, is in the
positive generator homotopy class in the actual punctured complex plane. -/
theorem hyperplaneComplexClutching_homotopic
    (τ₀ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch false z))
    (τ₁ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z,τ₀ z⟩ : HyperplaneTotal)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z,τ₁ z⟩ : HyperplaneTotal)))
    (n₀ : ∀ z,τ₀ z≠0) (n₁ : ∀ z,τ₁ z≠0) :
    (hyperplaneComplexClutchingLoop τ₀ τ₁ h₀ h₁ n₀ n₁).Homotopic (includeLoop (turnLoop 1)) := by
  apply (puncturedWinding_eq_iff_homotopic _ _).mp
  rw [hyperplaneComplexClutching_winding,puncturedWinding_include,winding_turnLoop]

end WP.ComplexPhaseHomotopy
