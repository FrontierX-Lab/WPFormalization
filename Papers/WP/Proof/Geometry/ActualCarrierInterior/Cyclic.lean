import Papers.WP.Proof.Geometry.ActualCarrierInterior.Shift

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierInterior
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial

/-- A subgroup of the actual ambient group preserving one full axis and
containing an ambient primitive hyperbolic element is cyclic. Its generator
is the actual primitive element, not an assumed abstract cyclic model. -/
theorem isCyclic_of_preserves_line (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (H : Subgroup Γ) (P : SL(2, ℝ))
    (hpres : ∀ d ∈ H, ∀ t : ℝ, (d : SL(2, ℝ)) • conjugateAxis P t ∈ range (conjugateAxis P))
    (g : Γ) (hg : g ∈ H) (hgt : 2 < |Matrix.trace (g : SL(2, ℝ)).val|)
    (hprim : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ g) : IsCyclic H := by
  apply (H.isCyclic_iff_exists_zpowers_eq_top).mpr
  refine ⟨g, le_antisymm (Subgroup.zpowers_le.mpr hg) ?_⟩
  intro d hd
  obtain ⟨r, hr⟩ := shift_of_line_preservation Γ d P (hpres d hd)
  obtain ⟨s, hs⟩ := shift_of_line_preservation Γ g P (hpres g hg)
  have hcomm := Axial.PrimitiveRoots.commute_of_axis_shifts Γ (conjugateAxis P) d g r s hr hs
  obtain ⟨n, hn⟩ := (Axial.PrimitiveRoots.commute_iff_zpow_of_primitive_root Γ g g hgt hprim
    1 (by norm_num) (by simp) d).mp hcomm
  exact Subgroup.mem_zpowers_iff.mpr ⟨n, hn.symm⟩

end WP.V5.Stage1.CarrierInterior
