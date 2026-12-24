import Papers.WP.Proof.Topology.Clutching.MarkedDiskFrames
import Papers.WP.Proof.Topology.Clutching.CircleWindingNormalization

noncomputable section
namespace WP.Geometry.MarkedFrameInvariance
open ProjectiveNodal ProjectiveLineBundle MarkedFubiniStudy MarkedClutching WP.CircleLift
open Set Topology Bundle

/-- The nonvanishing gauge extracted from a genuine continuous disk frame, rather than an
independently supplied scalar transition. -/
def diskGauge (a : Fin 4) (i : Bool) (s : ∀ b, MarkedCotangent a b)
    (hs : Continuous (fun z : ClosedDisk =>
      (⟨pointPatch i z,s (pointPatch i z)⟩ : MarkedCotangentTotal a))) : C(ClosedDisk,ℂ) :=
  ⟨diskCoefficient a i s,diskCoefficient_continuous a i s hs⟩

lemma diskGauge_ne_zero (a : Fin 4) (i : Bool) (s : ∀ b, MarkedCotangent a b)
    (hs : Continuous (fun z : ClosedDisk =>
      (⟨pointPatch i z,s (pointPatch i z)⟩ : MarkedCotangentTotal a)))
    (ns : ∀ z : ClosedDisk, s (pointPatch i z) ≠ 0) (z : ClosedDisk) :
    diskGauge a i s hs z ≠ 0 := diskCoefficient_ne_zero a i s ns z

def frameBoundaryMap (a : Fin 4) (s₀ s₁ : ∀ b, MarkedCotangent a b)
    (h₀ : Continuous (fun z : ClosedDisk =>
      (⟨pointPatch false z,s₀ (pointPatch false z)⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk =>
      (⟨pointPatch true z,s₁ (pointPatch true z)⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z : ClosedDisk, s₀ (pointPatch false z) ≠ 0)
    (n₁ : ∀ z : ClosedDisk, s₁ (pointPatch true z) ≠ 0) : C(Circle,Circle) :=
  phaseMap ⟨actualFrameTransition a s₀ s₁,actualFrameTransition_continuous a s₀ s₁ h₀ h₁ n₀⟩
    (actualFrameTransition_ne_zero a s₀ s₁ n₀ n₁)

lemma frameBoundaryMap_apply (a : Fin 4) (s₀ s₁ : ∀ b, MarkedCotangent a b)
    (h₀ : Continuous (fun z : ClosedDisk =>
      (⟨pointPatch false z,s₀ (pointPatch false z)⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk =>
      (⟨pointPatch true z,s₁ (pointPatch true z)⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z : ClosedDisk, s₀ (pointPatch false z) ≠ 0)
    (n₁ : ∀ z : ClosedDisk, s₁ (pointPatch true z) ≠ 0) (z : Circle) :
    frameBoundaryMap a s₀ s₁ h₀ h₁ n₀ n₁ z =
      z * phase (diskCoefficient a true s₁ (boundaryPoint z⁻¹))
        (diskCoefficient_ne_zero a true s₁ n₁ _) /
      phase (diskCoefficient a false s₀ (boundaryPoint z))
        (diskCoefficient_ne_zero a false s₀ n₀ _) := by
  let u := diskCoefficient a true s₁ (boundaryPoint z⁻¹)
  let v := diskCoefficient a false s₀ (boundaryPoint z)
  have hu : u ≠ 0 := diskCoefficient_ne_zero a true s₁ n₁ _
  have hv : v ≠ 0 := diskCoefficient_ne_zero a false s₀ n₀ _
  change phase (actualFrameTransition a s₀ s₁ z)
    (actualFrameTransition_ne_zero a s₀ s₁ n₀ n₁ z) = z * phase u hu / phase v hv
  calc
    _ = phase ((z : ℂ)*u/v) (div_ne_zero (mul_ne_zero z.coe_ne_zero hu) hv) := by
      apply Circle.ext
      simp only [phase_coe,actualFrameTransition_formula]
      rfl
    _ = phase ((z : ℂ)*u) (mul_ne_zero z.coe_ne_zero hu) / phase v hv :=
      phase_div _ _ _ _
    _ = z * phase u hu / phase v hv := by rw [phase_mul (z : ℂ) u z.coe_ne_zero hu,phase_of_circle]

lemma frameBoundaryMap_gauges (a : Fin 4) (s₀ s₁ : ∀ b, MarkedCotangent a b)
    (h₀ : Continuous (fun z : ClosedDisk =>
      (⟨pointPatch false z,s₀ (pointPatch false z)⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk =>
      (⟨pointPatch true z,s₁ (pointPatch true z)⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z : ClosedDisk, s₀ (pointPatch false z) ≠ 0)
    (n₁ : ∀ z : ClosedDisk, s₁ (pointPatch true z) ≠ 0) :
    frameBoundaryMap a s₀ s₁ h₀ h₁ n₀ n₁ =
      (ContinuousMap.id Circle * boundaryMap
        ((phaseMap (diskGauge a true s₁ h₁) (diskGauge_ne_zero a true s₁ h₁ n₁)).comp diskConj)) *
      (boundaryMap (phaseMap (diskGauge a false s₀ h₀) (diskGauge_ne_zero a false s₀ h₀ n₀)))⁻¹ := by
  apply DFunLike.ext
  intro z
  rw [frameBoundaryMap_apply]
  change z * phase (diskCoefficient a true s₁ (boundaryPoint z⁻¹))
      (diskCoefficient_ne_zero a true s₁ n₁ _) /
    phase (diskCoefficient a false s₀ (boundaryPoint z)) (diskCoefficient_ne_zero a false s₀ n₀ _) =
    (z * phase (diskCoefficient a true s₁ (diskConj (boundaryPoint z)))
      (diskCoefficient_ne_zero a true s₁ n₁ _)) *
      (phase (diskCoefficient a false s₀ (boundaryPoint z)) (diskCoefficient_ne_zero a false s₀ n₀ _))⁻¹
  apply Circle.ext
  simp only [Circle.coe_mul,Circle.coe_inv,phase_coe,diskConj_boundary,div_eq_mul_inv]

/-- Changing to any actual continuous, nonzero frames on the two closed coordinate disks
preserves the clutching winding of the same marked line. There is no condition on their
extension away from their respective disks. -/
lemma winding_frameBoundaryMap (a : Fin 4) (s₀ s₁ : ∀ b, MarkedCotangent a b)
    (h₀ : Continuous (fun z : ClosedDisk =>
      (⟨pointPatch false z,s₀ (pointPatch false z)⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk =>
      (⟨pointPatch true z,s₁ (pointPatch true z)⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z : ClosedDisk, s₀ (pointPatch false z) ≠ 0)
    (n₁ : ∀ z : ClosedDisk, s₁ (pointPatch true z) ≠ 0) :
    winding (normalizedLoop (frameBoundaryMap a s₀ s₁ h₀ h₁ n₀ n₁)) = winding (frameLoop a) := by
  rw [frameBoundaryMap_gauges,frame_winding]
  exact winding_identity_nonzero_disk_gauge_changes (diskGauge a false s₀ h₀)
    (diskGauge a true s₁ h₁) (diskGauge_ne_zero a false s₀ h₀ n₀)
    (diskGauge_ne_zero a true s₁ h₁ n₁)

end WP.Geometry.MarkedFrameInvariance
