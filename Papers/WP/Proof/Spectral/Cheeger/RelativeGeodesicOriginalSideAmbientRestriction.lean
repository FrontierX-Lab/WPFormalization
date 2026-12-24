import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Constructions

/-! The regular open side inside a closed carrier has an actual ambient
extension with the same frontier on the physical interior. -/

set_option autoImplicit false
open Set

namespace WP.Spectral.RelativeGeodesic

/-- Regularizing the ambient image of a regular relative side preserves
membership and frontier at every point of the physical interior. -/
theorem regular_relative_side_ambient_interior
    {X : Type*} [TopologicalSpace X] (Y : Set X) (D : Set Y)
    (hD : IsOpen D) (hRegular : interior (closure D) = D) :
    let E := interior (closure (Subtype.val '' D))
    IsOpen E ∧ interior (closure E) = E ∧
      ∀ x : Y, x.val ∈ interior Y →
        (x.val ∈ E ↔ x ∈ D) ∧ (x.val ∈ frontier E ↔ x ∈ frontier D) := by
  let S := (Subtype.val : Y → X) '' D
  let E := interior (closure S)
  have hEO : IsOpen E := isOpen_interior
  have hCloseLE : closure E ⊆ closure S := closure_minimal interior_subset isClosed_closure
  have hRegularE : interior (closure E) = E := by
    exact subset_antisymm (interior_mono hCloseLE) (hEO.subset_interior_iff.mpr subset_closure)
  have hClosure (x : Y) : x ∈ closure D ↔ x.val ∈ closure S := closure_subtype
  obtain ⟨W,hWO,hW⟩ := isOpen_induced_iff.mp hD
  have hWYS : W ∩ interior Y ⊆ S := by
    rintro y ⟨hyW,hy⟩
    have hSub : (⟨y,interior_subset hy⟩ : Y) ∈ D := hW ▸ hyW
    exact ⟨⟨y,interior_subset hy⟩,hSub,rfl⟩
  have hWYE : W ∩ interior Y ⊆ E :=
    (hWO.inter isOpen_interior).subset_interior_iff.mpr (hWYS.trans subset_closure)
  have hEC : (Subtype.val : Y → X) ⁻¹' E ⊆ closure D :=
    fun x hx => (hClosure x).mpr (interior_subset hx)
  have hED : (Subtype.val : Y → X) ⁻¹' E ⊆ D :=
    hRegular ▸ (hEO.preimage continuous_subtype_val).subset_interior_iff.mpr hEC
  have hSide (x : Y) (hx : x.val ∈ interior Y) : x.val ∈ E ↔ x ∈ D :=
    ⟨fun h => hED h,fun h => by
      have hw : x ∈ (Subtype.val : Y → X) ⁻¹' W := hW.symm ▸ h
      exact hWYE ⟨hw,hx⟩⟩
  have hLocalClosure (x : Y) (hx : x.val ∈ interior Y) :
      x.val ∈ closure E ↔ x ∈ closure D := by
    refine ⟨fun h => (hClosure x).mpr (hCloseLE h),?_⟩
    intro h
    apply mem_closure_iff.mpr
    intro B hBO hxB
    obtain ⟨y,⟨hyB,hyY⟩,⟨z,hz,rfl⟩⟩ :=
      mem_closure_iff.mp ((hClosure x).mp h) (B ∩ interior Y) (hBO.inter isOpen_interior) ⟨hxB,hx⟩
    exact ⟨z.val,hyB,(hSide z hyY).mpr hz⟩
  exact ⟨hEO,hRegularE,fun x hx =>
    ⟨hSide x hx,by
      rw [frontier,frontier,hEO.interior_eq,hD.interior_eq]
      exact and_congr (hLocalClosure x hx) (not_congr (hSide x hx))⟩⟩

/-- Pullback along an actual open continuous coordinate map preserves
regular openness and carries the whole local frontier. -/
theorem regular_open_pullback_frontier
    {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] (φ : Z → X)
    (hφ : Continuous φ) (hOpen : IsOpenMap φ) (E : Set X)
    (hE : IsOpen E) (hRegular : interior (closure E) = E) :
    IsOpen (φ ⁻¹' E) ∧ interior (closure (φ ⁻¹' E)) = φ ⁻¹' E ∧
      frontier (φ ⁻¹' E) = φ ⁻¹' frontier E := by
  have hInt (S : Set X) : φ ⁻¹' interior S = interior (φ ⁻¹' S) := by
    refine subset_antisymm ((isOpen_interior.preimage hφ).subset_interior_iff.mpr
      (preimage_mono interior_subset)) ?_
    intro z hz
    have hImg : φ '' interior (φ ⁻¹' S) ⊆ S := by
      rintro _ ⟨w,hw,rfl⟩
      exact (show w ∈ φ ⁻¹' S from interior_subset hw)
    exact ((hOpen _ isOpen_interior).subset_interior_iff.mpr hImg) ⟨z,hz,rfl⟩
  have hC := hOpen.preimage_closure_eq_closure_preimage hφ E
  have hEO := hE.preimage hφ
  refine ⟨hEO,?_,?_⟩
  · rw [← hC,← hInt,hRegular]
  · rw [frontier,frontier,hEO.interior_eq,hE.interior_eq,← hC,preimage_sdiff]

end WP.Spectral.RelativeGeodesic
