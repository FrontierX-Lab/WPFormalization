import Papers.WP.Proof.Topology.Clutching.ComplexClutchingLoops

noncomputable section
namespace WP.ComplexPhaseHomotopy
open WP.CircleLift WP.Geometry WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open WP.Geometry.MarkedFrameInvariance WP.Geometry.HyperplaneFrameInvariance
open WP.Geometry.MarkedClutching Set Topology Bundle

def markedLocalTransitionMap (a : Fin 4)
    (s₀ : ∀ z : ClosedDisk,MarkedCotangent a (pointPatch false z))
    (s₁ : ∀ z : ClosedDisk,MarkedCotangent a (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z,s₀ z⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z,s₁ z⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z,s₀ z≠0) : C(Circle,ℂ) :=
  ⟨localFrameTransition a s₀ s₁,
    actualFrameTransition_continuous a (extendDiskFrame a false s₀) (extendDiskFrame a true s₁)
      (extendDiskFrame_continuous_on_disk a false s₀ h₀)
      (extendDiskFrame_continuous_on_disk a true s₁ h₁)
      (extendDiskFrame_ne_zero_on_disk a false s₀ n₀)⟩

theorem markedLocalTransitionMap_ne_zero (a : Fin 4)
    (s₀ : ∀ z : ClosedDisk,MarkedCotangent a (pointPatch false z))
    (s₁ : ∀ z : ClosedDisk,MarkedCotangent a (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z,s₀ z⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z,s₁ z⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z,s₀ z≠0) (n₁ : ∀ z,s₁ z≠0) (z : Circle) :
    markedLocalTransitionMap a s₀ s₁ h₀ h₁ n₀ z ≠ 0 :=
  actualFrameTransition_ne_zero a (extendDiskFrame a false s₀) (extendDiskFrame a true s₁)
    (extendDiskFrame_ne_zero_on_disk a false s₀ n₀)
    (extendDiskFrame_ne_zero_on_disk a true s₁ n₁) z

def markedComplexClutchingLoop (a : Fin 4)
    (s₀ : ∀ z : ClosedDisk,MarkedCotangent a (pointPatch false z))
    (s₁ : ∀ z : ClosedDisk,MarkedCotangent a (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z,s₀ z⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z,s₁ z⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z,s₀ z≠0) (n₁ : ∀ z,s₁ z≠0) : Path nonzeroOne nonzeroOne :=
  normalizedComplexLoop (markedLocalTransitionMap a s₀ s₁ h₀ h₁ n₀)
    (markedLocalTransitionMap_ne_zero a s₀ s₁ h₀ h₁ n₀ n₁)

theorem markedComplexClutching_phase (a : Fin 4)
    (s₀ : ∀ z : ClosedDisk,MarkedCotangent a (pointPatch false z))
    (s₁ : ∀ z : ClosedDisk,MarkedCotangent a (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z,s₀ z⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z,s₁ z⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z,s₀ z≠0) (n₁ : ∀ z,s₁ z≠0) :
    phaseLoop (markedComplexClutchingLoop a s₀ s₁ h₀ h₁ n₀ n₁) =
      normalizedLoop (localFrameBoundaryMap a s₀ s₁ h₀ h₁ n₀ n₁) := by
  unfold markedComplexClutchingLoop
  rw [phaseLoop_normalizedComplexLoop]
  rfl

theorem markedComplexClutching_winding (a : Fin 4)
    (s₀ : ∀ z : ClosedDisk,MarkedCotangent a (pointPatch false z))
    (s₁ : ∀ z : ClosedDisk,MarkedCotangent a (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z,s₀ z⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z,s₁ z⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z,s₀ z≠0) (n₁ : ∀ z,s₁ z≠0) :
    puncturedWinding (markedComplexClutchingLoop a s₀ s₁ h₀ h₁ n₀ n₁) = 1 := by
  rw [puncturedWinding,markedComplexClutching_phase,winding_localFrameBoundaryMap,frame_winding]

theorem markedComplexClutching_homotopic (a : Fin 4)
    (s₀ : ∀ z : ClosedDisk,MarkedCotangent a (pointPatch false z))
    (s₁ : ∀ z : ClosedDisk,MarkedCotangent a (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z,s₀ z⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z,s₁ z⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z,s₀ z≠0) (n₁ : ∀ z,s₁ z≠0) :
    (markedComplexClutchingLoop a s₀ s₁ h₀ h₁ n₀ n₁).Homotopic (includeLoop (turnLoop 1)) := by
  apply (puncturedWinding_eq_iff_homotopic _ _).mp
  rw [markedComplexClutching_winding,puncturedWinding_include,winding_turnLoop]

/-- The actual complex loops themselves agree through the same bundle isomorphism, before
unit normalization, covering winding, or homotopy classification is applied. -/
theorem hyperplaneComplexClutching_eq_marked (a : Fin 4)
    (τ₀ : ∀ z : ClosedDisk,HyperplaneFiber (pointPatch false z))
    (τ₁ : ∀ z : ClosedDisk,HyperplaneFiber (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z,τ₀ z⟩ : HyperplaneTotal)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z,τ₁ z⟩ : HyperplaneTotal)))
    (n₀ : ∀ z,τ₀ z≠0) (n₁ : ∀ z,τ₁ z≠0) :
    hyperplaneComplexClutchingLoop τ₀ τ₁ h₀ h₁ n₀ n₁ =
      markedComplexClutchingLoop a (pullHyperplaneDiskFrame a false τ₀) (pullHyperplaneDiskFrame a true τ₁)
        (pullHyperplaneDiskFrame_continuous a false τ₀ h₀)
        (pullHyperplaneDiskFrame_continuous a true τ₁ h₁)
        (pullHyperplaneDiskFrame_ne_zero a false τ₀ n₀)
        (pullHyperplaneDiskFrame_ne_zero a true τ₁ n₁) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change hyperplaneLocalFrameTransition τ₀ τ₁ (turnLoop 1 t) / hyperplaneLocalFrameTransition τ₀ τ₁ 1 =
    localFrameTransition a (pullHyperplaneDiskFrame a false τ₀) (pullHyperplaneDiskFrame a true τ₁)
      (turnLoop 1 t) /
    localFrameTransition a (pullHyperplaneDiskFrame a false τ₀) (pullHyperplaneDiskFrame a true τ₁) 1
  rw [hyperplaneLocalFrameTransition_eq_marked a τ₀ τ₁,
    hyperplaneLocalFrameTransition_eq_marked a τ₀ τ₁]

end WP.ComplexPhaseHomotopy
