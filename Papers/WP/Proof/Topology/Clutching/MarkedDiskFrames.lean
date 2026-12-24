import Papers.WP.Proof.Topology.Clutching.CircleDiskGauge
import Papers.WP.Proof.Topology.Clutching.MarkedCotangentClutchingIntegral

noncomputable section
namespace WP.Geometry.MarkedFrameInvariance
open ProjectiveNodal ProjectiveLineBundle MarkedFubiniStudy MarkedClutching WP.CircleLift FubiniStudy
open Set Topology Bundle

/-- The genuine fiber coordinate of an actual section, using the existing analytic bundle map
and actual Hom-bundle trivialization. Values off the chart are not used. -/
def patchCoefficient (a : Fin 4) (i : Bool) (s : ∀ b, MarkedCotangent a b) (b : PLine) : ℂ :=
  hyperplaneChartCoefficient i (markedCotangentHyperplaneHomeomorph a ⟨b,s b⟩)

lemma patchCoefficient_eq (a : Fin 4) (i : Bool) (s : ∀ b, MarkedCotangent a b) (b : PLine)
    (hb : b ∈ (lineChart i).source) :
    patchCoefficient a i s b = markedFSChartCoordinate a i b hb (s b) := by
  rw [patchCoefficient,markedCotangentHyperplaneHomeomorph_fiber,hyperplaneChartCoefficient_eq i _ hb]
  rfl

/-- Restriction to the actual closed coordinate disk of the original projective base. -/
def diskCoefficient (a : Fin 4) (i : Bool) (s : ∀ b, MarkedCotangent a b) (z : ClosedDisk) : ℂ :=
  patchCoefficient a i s (pointPatch i z)

lemma diskCoefficient_continuous (a : Fin 4) (i : Bool) (s : ∀ b, MarkedCotangent a b)
    (hs : Continuous (fun z : ClosedDisk =>
      (⟨pointPatch i z,s (pointPatch i z)⟩ : MarkedCotangentTotal a))) :
    Continuous (diskCoefficient a i s) := by
  have hh := (markedCotangentHyperplaneHomeomorph a).continuous.comp hs
  have hr : ∀ z : ClosedDisk,
      (markedCotangentHyperplaneHomeomorph a ⟨pointPatch i z,s (pointPatch i z)⟩).proj ∈
        (lineChart i).source := by
    intro z
    rw [markedCotangentHyperplaneHomeomorph_proj]
    exact pointPatch_mem_lineChart i z
  exact (hyperplaneChartCoefficient_continuousOn i).comp_continuous hh hr

lemma diskCoefficient_ne_zero (a : Fin 4) (i : Bool) (s : ∀ b, MarkedCotangent a b)
    (hs : ∀ z : ClosedDisk, s (pointPatch i z) ≠ 0) (z : ClosedDisk) :
    diskCoefficient a i s z ≠ 0 := by
  rw [diskCoefficient,patchCoefficient_eq a i s _ (pointPatch_mem_lineChart i z)]
  exact (map_ne_zero_iff (markedFSChartCoordinate a i _ (pointPatch_mem_lineChart i z))
    (markedFSChartCoordinate a i _ (pointPatch_mem_lineChart i z)).injective).mpr (hs z)

lemma patchCoefficient_transition (a : Fin 4) (s : ∀ b, MarkedCotangent a b) (z : ℂ) (hz : z ≠ 0) :
    patchCoefficient a true s (z:PLine) = patchCoefficient a false s (z:PLine) / z := by
  rw [patchCoefficient_eq a true s _ (finite_nonzero_mem_inverse_chart z hz),
    patchCoefficient_eq a false s _ (finite_mem_chart z)]
  exact marked_FS_finite_transition a z hz _

lemma inverse_boundary_base (z : Circle) :
    pointPatch true (boundaryPoint z⁻¹) = pointPatch false (boundaryPoint z) := by
  simp only [pointPatch,WP.CircleLift.boundaryPoint,ite_true,Bool.false_eq_true,ite_false,Circle.coe_inv]
  rw [OnePointMobiusTopology.reciprocal_coe (z : ℂ)⁻¹ (inv_ne_zero z.coe_ne_zero),inv_inv]

lemma inverse_boundary_coefficient (a : Fin 4) (s : ∀ b, MarkedCotangent a b) (z : Circle) :
    diskCoefficient a true s (boundaryPoint z⁻¹) =
      patchCoefficient a true s (pointPatch false (boundaryPoint z)) := by
  rw [diskCoefficient,inverse_boundary_base]

/-- The actual infinite-side frame written in finite coordinates at the same equatorial point. -/
lemma finite_coefficient_infinite_frame (a : Fin 4) (s : ∀ b, MarkedCotangent a b) (z : Circle) :
    patchCoefficient a false s ((z : ℂ):PLine) =
      (z : ℂ) * diskCoefficient a true s (boundaryPoint z⁻¹) := by
  rw [inverse_boundary_coefficient]
  change patchCoefficient a false s ((z : ℂ):PLine) =
    (z : ℂ) * patchCoefficient a true s ((z : ℂ):PLine)
  rw [patchCoefficient_transition a s z z.coe_ne_zero]
  field_simp

/-- The frame transition is computed from actual sections in one and the same fiber. -/
def actualFrameTransition (a : Fin 4) (s₀ s₁ : ∀ b, MarkedCotangent a b) (z : Circle) : ℂ :=
  patchCoefficient a false s₁ ((z : ℂ):PLine) /
    patchCoefficient a false s₀ ((z : ℂ):PLine)

lemma actualFrameTransition_formula (a : Fin 4) (s₀ s₁ : ∀ b, MarkedCotangent a b) (z : Circle) :
    actualFrameTransition a s₀ s₁ z =
      (z : ℂ) * diskCoefficient a true s₁ (boundaryPoint z⁻¹) /
        diskCoefficient a false s₀ (boundaryPoint z) := by
  rw [actualFrameTransition,finite_coefficient_infinite_frame]
  rfl

end WP.Geometry.MarkedFrameInvariance

namespace WP.Geometry.MarkedFrameInvariance
open ProjectiveNodal ProjectiveLineBundle MarkedFubiniStudy MarkedClutching WP.CircleLift FubiniStudy
open Set Topology Bundle

lemma actualFrameTransition_smul (a : Fin 4) (s₀ s₁ : ∀ b, MarkedCotangent a b)
    (h₀ : ∀ z : ClosedDisk, s₀ (pointPatch false z) ≠ 0) (z : Circle) :
    s₁ ((z : ℂ):PLine) = actualFrameTransition a s₀ s₁ z • s₀ ((z : ℂ):PLine) := by
  apply (markedFSChartCoordinate a false ((z : ℂ):PLine) (finite_mem_chart z)).injective
  rw [(markedFSChartCoordinate a false ((z : ℂ):PLine) (finite_mem_chart z)).map_smul]
  rw [←patchCoefficient_eq a false s₁ _ (finite_mem_chart z),
    ←patchCoefficient_eq a false s₀ _ (finite_mem_chart z),smul_eq_mul]
  have hn : patchCoefficient a false s₀ ((z : ℂ):PLine) ≠ 0 :=
    diskCoefficient_ne_zero a false s₀ h₀ (boundaryPoint z)
  exact (div_mul_cancel₀ _ hn).symm

lemma actualFrameTransition_ne_zero (a : Fin 4) (s₀ s₁ : ∀ b, MarkedCotangent a b)
    (h₀ : ∀ z : ClosedDisk, s₀ (pointPatch false z) ≠ 0)
    (h₁ : ∀ z : ClosedDisk, s₁ (pointPatch true z) ≠ 0) (z : Circle) :
    actualFrameTransition a s₀ s₁ z ≠ 0 := by
  rw [actualFrameTransition_formula]
  exact div_ne_zero
    (mul_ne_zero z.coe_ne_zero (diskCoefficient_ne_zero a true s₁ h₁ _))
    (diskCoefficient_ne_zero a false s₀ h₀ _)

lemma actualFrameTransition_continuous (a : Fin 4) (s₀ s₁ : ∀ b, MarkedCotangent a b)
    (h₀ : Continuous (fun z : ClosedDisk =>
      (⟨pointPatch false z,s₀ (pointPatch false z)⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk =>
      (⟨pointPatch true z,s₁ (pointPatch true z)⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z : ClosedDisk, s₀ (pointPatch false z) ≠ 0) :
    Continuous (actualFrameTransition a s₀ s₁) := by
  have he : actualFrameTransition a s₀ s₁ = fun z : Circle =>
      (z : ℂ) * diskCoefficient a true s₁ (boundaryPoint z⁻¹) /
        diskCoefficient a false s₀ (boundaryPoint z) := funext (actualFrameTransition_formula a s₀ s₁)
  rw [he]
  exact (continuous_subtype_val.mul ((diskCoefficient_continuous a true s₁ h₁).comp
    (boundaryPoint_continuous.comp (continuous_inv : Continuous (fun z : Circle => z⁻¹))))).div
    ((diskCoefficient_continuous a false s₀ h₀).comp boundaryPoint_continuous)
    (fun z => diskCoefficient_ne_zero a false s₀ n₀ (boundaryPoint z))

end WP.Geometry.MarkedFrameInvariance
