import Papers.WP.Proof.Local.FunnelConfinement.Metric
import Papers.WP.Proof.Local.Representation.PSLAction

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.FunnelConfinement
open WP.V5.Local WP.V5.Local.Representation

/-- If an actual PSL isometry preserves C but moves the root's complement
component, its actual Poincare displacement is at least twice the root's
distance from C. The component-mover property is an explicit INTERMEDIATE
geometric premise here, not assumed for a full-support tuple or put in a
source interface. -/
theorem twice_infDist_le_displacement (C : Set UpperHalfPlane) (g : PSL2)
    (hC : g • C=C) (x : UpperHalfPlane) (hx : x ∈ Cᶜ)
    (hMove : connectedComponentIn Cᶜ x≠connectedComponentIn Cᶜ (g • x)) :
    2*infDist x C≤dist x (g • x) := by
  have hImage : (fun z : UpperHalfPlane => g • z) '' C=C := hC
  have hy : g • x ∈ Cᶜ := by
    intro hy
    obtain ⟨z,hz,he⟩ := hImage.symm.subset hy
    have hzX := (isometry_smul UpperHalfPlane g).injective he
    exact hx (hzX ▸ hz)
  have he : infDist (g • x) C=infDist x C := by
    calc
      _ = infDist (g • x) ((fun z : UpperHalfPlane => g • z) '' C) :=
        congrArg (infDist (g • x)) hImage.symm
      _ = _ := infDist_image (isometry_smul UpperHalfPlane g)
  have hd := infDist_add_infDist_le_of_different_components C x (g • x) hx hy hMove
  rw [he] at hd
  linarith

/-- Necessary exact R/2 confinement step for a literal actual based tuple.
The still-open full-support-to-component-mover argument is NOT assumed as
part of any model or falsely declared completed by this partial theorem. -/
theorem tuple_root_distance_le_half (C : Set UpperHalfPlane) {j : ℕ}
    (a : Fin j → PSL2) (hC : ∀ i, a i • C=C) (x : UpperHalfPlane)
    (hx : x ∈ Cᶜ) (R : ℝ) (hWindow : ∀ i, dist x (a i • x)≤R)
    (hMover : ∃ i, connectedComponentIn Cᶜ x≠connectedComponentIn Cᶜ (a i • x)) :
    infDist x C≤R/2 := by
  obtain ⟨i,hi⟩ := hMover
  have hd := twice_infDist_le_displacement C (a i) (hC i) x hx hi
  linarith [hWindow i]

end WP.V5.Local.FunnelConfinement
