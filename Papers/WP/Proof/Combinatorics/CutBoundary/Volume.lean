import Papers.WP.Proof.Combinatorics.CutBoundary.Ordering
import Papers.WP.Proof.Marked.ExternalBoundaryPermutation
import Papers.WP.Proof.Geometry.Bridge

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.CutBoundary
open WP.External WP.V5.Local.CutSlot WP.Task2.CoefficientsWindows
open scoped BigOperators

/-- Actual same-G WP volumes respect a complete reordering of physical
boundary lengths, by the ordinary finite volume-polynomial realization. -/
theorem actual_wp_volume_reindex (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n m : ℕ) (L : Fin m → ℝ) (e : Fin n ≃ Fin m)
    (hs : Stable g m) (hL : ∀ i, 0 ≤ L i) :
    wpVolume G g n (L ∘ e)=wpVolume G g m L := by
  have hnm : n=m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  have hsn : Stable g n := by simpa only [hnm] using hs
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G g n (L ∘ e) hsn (fun i => hL (e i)),
    Geometry.wpVolume_eq_boundaryVolumeModel P G g m L hs hL]
  exact boundaryVolumeModel_reindex P g n m L e

/-- The actual cut component volume equals its prescribed-side-plus-cusps
WP volume with EXACTLY the physical length of each incident edge. -/
theorem actual_cut_component_volume (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {n r k : ℕ} (D : MulticurveCutData n r) (v : Fin D.components)
    (lab : Fin k ≃ CarrierSide D v) (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hs : Stable (D.genus v) (D.boundaryCount v)) :
    wpVolume G (D.genus v) (D.boundaryCount v) (D.boundaryLengths x v)=
      wpVolume G (D.genus v) (k+cuspCount D v)
        (extendBoundaryLengths (k+cuspCount D v) (physicalSlotLengths D v lab x)) := by
  have he := actual_wp_volume_reindex P G (D.genus v) (k+cuspCount D v) (D.boundaryCount v)
    (D.boundaryLengths x v) (boundaryOrdering D v lab) hs (actual_boundary_lengths_nonneg D v x hx)
  rw [boundary_lengths_ordered] at he
  exact he.symm

end WP.V5.Stage1.CutBoundary
