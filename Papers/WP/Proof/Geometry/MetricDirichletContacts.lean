import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

noncomputable section
open scoped Pointwise
open Set

namespace WP.Geometry.MetricDirichlet

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]

/-- The genuine metric Dirichlet inequalities for the given action. -/
def cell (o : X) : Set X := {z | ∀ g : G, dist z o ≤ dist z (g • o)}

/-- Actual distance equality at an original orbit site. -/
def contact (o : X) (g : G) : Set X := {z ∈ cell (G := G) o | dist z o = dist z (g • o)}

variable [IsIsometricSMul G X]

theorem dist_inv_smul_left (g : G) (z o : X) : dist (g⁻¹ • z) o = dist z (g • o) := by
  simpa only [smul_inv_smul] using ((isometry_smul X g).dist_eq (g⁻¹ • z) o).symm

/-- A metric contact is exactly the true overlap with the translated Dirichlet cell. -/
theorem contact_eq_cell_inter_translate (o : X) (g : G) :
    contact o g = cell (G := G) o ∩ g • cell (G := G) o := by
  ext z
  constructor
  · rintro ⟨hz, he⟩
    refine ⟨hz, mem_smul_set_iff_inv_smul_mem.mpr ?_⟩
    intro a
    have hr : dist (g⁻¹ • z) (a • o) = dist z ((g * a) • o) := by
      simpa only [smul_inv_smul, mul_smul] using
        ((isometry_smul X g).dist_eq (g⁻¹ • z) (a • o)).symm
    rw [dist_inv_smul_left, hr, ← he]
    exact hz (g * a)
  · rintro ⟨hz, ht⟩
    have hw : g⁻¹ • z ∈ cell (G := G) o := mem_smul_set_iff_inv_smul_mem.mp ht
    have hh := hw g⁻¹
    rw [dist_inv_smul_left, (isometry_smul X g⁻¹).dist_eq] at hh
    exact ⟨hz, le_antisymm (hz g) hh⟩

/-- The original inverse group element maps the actual whole contact exactly to its
opposite original contact; no side-pairing table is an input. -/
theorem inv_smul_contact (o : X) (g : G) : g⁻¹ • contact o g = contact o g⁻¹ := by
  rw [contact_eq_cell_inter_translate, contact_eq_cell_inter_translate]
  ext z
  simp only [mem_smul_set_iff_inv_smul_mem, inv_inv, mem_inter_iff, inv_smul_smul]
  exact and_comm

/-- Pointwise form of the same exact opposite-contact identification. -/
theorem inv_smul_mem_contact_iff (o : X) (g : G) (z : X) :
    g⁻¹ • z ∈ contact o g⁻¹ ↔ z ∈ contact o g := by
  rw [← inv_smul_contact o g, smul_mem_smul_set_iff]

end WP.Geometry.MetricDirichlet
