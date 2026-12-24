import Papers.WP.Proof.Local.ConformalWitness.SpineComplement.FirstHit
import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.NativeCover
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-! A genuine local-to-AMBIENT nonseparation bridge. No ambient pi1 or
nonperipheral/geodesic realization property is assumed or inferred by genus. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.NonseparatingCurves

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.SpineComplement

/-- A local complement around the ENTIRE closed curve controls the entire
ambient complement, by actual first-hit paths on the same ambient space. -/
theorem complement_pathConnected_of_local {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (C : Set X) (hC : IsClosed C) (hCne : C.Nonempty)
    (V : Set X) (hV : IsOpen V) (hCV : C ⊆ V) (hConn : IsPathConnected (V \ C)) :
    IsPathConnected Cᶜ := by
  obtain ⟨y, hy⟩ := hCne
  apply complement_pathConnected_of_paths C hC _ V hV hCV hConn
  intro x _
  exact ⟨y, hy, ⟨PathConnectedSpace.somePath x y⟩⟩

/-- The ORIGINAL effective quotient is path connected, without finite area. -/
theorem native_pathConnected (Gamma : SurfaceGroup) : PathConnectedSpace (OrbitSurface Gamma) :=
  (projection_surjective Gamma).pathConnectedSpace (continuous_projection Gamma)

/-- Actual local nonseparation yields actual ambient nonseparation. This is
not the assertion that an arbitrary handle inclusion is pi1-injective. -/
theorem actual_complement_pathConnected (Gamma : SurfaceGroup)
    (C : Set (OrbitSurface Gamma)) (hC : IsClosed C) (hCne : C.Nonempty)
    (V : Set (OrbitSurface Gamma)) (hV : IsOpen V) (hCV : C ⊆ V)
    (hConn : IsPathConnected (V \ C)) : IsPathConnected Cᶜ := by
  let := native_pathConnected Gamma
  exact complement_pathConnected_of_local C hC hCne V hV hCV hConn

/-- True complement homeomorphism: no topology on either surface is replaced. -/
def complementHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (C : Set X) : {x : X | x ∉ C} ≃ₜ {y : Y | y ∉ e '' C} :=
  e.subtype (fun _x => not_congr e.injective.mem_set_image.symm)

theorem nonseparating_image_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (C : Set X) : IsPathConnected Cᶜ ↔ IsPathConnected (e '' C)ᶜ := by
  rw [isPathConnected_iff_pathConnectedSpace, isPathConnected_iff_pathConnectedSpace]
  constructor
  · intro h
    let := h
    exact (complementHomeomorph e C).pathConnectedSpace
  · intro h
    let := h
    exact (complementHomeomorph e C).symm.pathConnectedSpace

end WP.V5.Local.ConformalWitness.NonseparatingCurves
