import Papers.WP.Proof.Topology.Clutching.MarkedFrameChange
import Papers.WP.Proof.Topology.Clutching.DependentSectionExtension

noncomputable section
namespace WP.Geometry.MarkedFrameInvariance
open ProjectiveNodal ProjectiveLineBundle MarkedFubiniStudy MarkedClutching WP.CircleLift
open Set Topology Bundle

lemma diskBase_injective (i : Bool) : Function.Injective (fun z : ClosedDisk => pointPatch i z) :=
  (pointPatch_isOpenEmbedding i).injective.comp Subtype.coe_injective

/-- Equality transport extends a genuine dependent disk frame in the original fibers.
The extension has no regularity requirement outside the disk. -/
def extendDiskFrame (a : Fin 4) (i : Bool)
    (s : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch i z)) : ∀ b, MarkedCotangent a b :=
  WP.DependentSection.extendSection (fun z : ClosedDisk => pointPatch i z) (diskBase_injective i) s

lemma extendDiskFrame_apply (a : Fin 4) (i : Bool)
    (s : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch i z)) (z : ClosedDisk) :
    extendDiskFrame a i s (pointPatch i z) = s z :=
  WP.DependentSection.extendSection_apply _ _ _ z

lemma extendDiskFrame_continuous_on_disk (a : Fin 4) (i : Bool)
    (s : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch i z))
    (hs : Continuous (fun z : ClosedDisk => (⟨pointPatch i z,s z⟩ : MarkedCotangentTotal a))) :
    Continuous (fun z : ClosedDisk =>
      (⟨pointPatch i z,extendDiskFrame a i s (pointPatch i z)⟩ : MarkedCotangentTotal a)) := by
  simpa only [extendDiskFrame_apply] using hs

lemma extendDiskFrame_ne_zero_on_disk (a : Fin 4) (i : Bool)
    (s : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch i z)) (hs : ∀ z, s z ≠ 0) (z : ClosedDisk) :
    extendDiskFrame a i s (pointPatch i z) ≠ 0 := by
  rw [extendDiskFrame_apply]
  exact hs z

def localFrameTransition (a : Fin 4)
    (s₀ : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch false z))
    (s₁ : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch true z)) (z : Circle) : ℂ :=
  actualFrameTransition a (extendDiskFrame a false s₀) (extendDiskFrame a true s₁) z

private lemma transport_section {B : Type*} {E : B → Type*} (s : ∀ b,E b) {b c : B} (h : b=c) :
    h ▸ s b = s c := by cases h; rfl

/-- This is an equality in one actual marked fiber, including the necessary equality transport
from the reciprocal chart. Thus the computed clutching scalar relates the given local frames. -/
lemma localFrameTransition_smul (a : Fin 4)
    (s₀ : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch false z))
    (s₁ : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch true z))
    (n₀ : ∀ z, s₀ z ≠ 0) (z : Circle) :
    (inverse_boundary_base z ▸ s₁ (WP.CircleLift.boundaryPoint z⁻¹)) =
      localFrameTransition a s₀ s₁ z • s₀ (WP.CircleLift.boundaryPoint z) := by
  have ht : (inverse_boundary_base z ▸ s₁ (WP.CircleLift.boundaryPoint z⁻¹)) =
      extendDiskFrame a true s₁ (pointPatch false (WP.CircleLift.boundaryPoint z)) := by
    rw [←extendDiskFrame_apply a true s₁ (WP.CircleLift.boundaryPoint z⁻¹)]
    exact transport_section _ (inverse_boundary_base z)
  rw [ht]
  have hh := actualFrameTransition_smul a (extendDiskFrame a false s₀) (extendDiskFrame a true s₁)
    (extendDiskFrame_ne_zero_on_disk a false s₀ n₀) z
  change extendDiskFrame a true s₁ (pointPatch false (WP.CircleLift.boundaryPoint z)) =
    localFrameTransition a s₀ s₁ z •
      extendDiskFrame a false s₀ (pointPatch false (WP.CircleLift.boundaryPoint z)) at hh
  rw [extendDiskFrame_apply] at hh
  exact hh

def localFrameBoundaryMap (a : Fin 4)
    (s₀ : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch false z))
    (s₁ : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z,s₀ z⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z,s₁ z⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z, s₀ z ≠ 0) (n₁ : ∀ z, s₁ z ≠ 0) : C(Circle,Circle) :=
  frameBoundaryMap a (extendDiskFrame a false s₀) (extendDiskFrame a true s₁)
    (extendDiskFrame_continuous_on_disk a false s₀ h₀)
    (extendDiskFrame_continuous_on_disk a true s₁ h₁)
    (extendDiskFrame_ne_zero_on_disk a false s₀ n₀)
    (extendDiskFrame_ne_zero_on_disk a true s₁ n₁)

/-- Full local-frame formulation: arbitrary actual continuous nonzero disk sections suffice;
no preexisting global extension and no extra regularity outside either disk are assumed. -/
lemma winding_localFrameBoundaryMap (a : Fin 4)
    (s₀ : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch false z))
    (s₁ : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z,s₀ z⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z,s₁ z⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z, s₀ z ≠ 0) (n₁ : ∀ z, s₁ z ≠ 0) :
    winding (normalizedLoop (localFrameBoundaryMap a s₀ s₁ h₀ h₁ n₀ n₁)) = winding (frameLoop a) :=
  winding_frameBoundaryMap a _ _ _ _ _ _

end WP.Geometry.MarkedFrameInvariance
