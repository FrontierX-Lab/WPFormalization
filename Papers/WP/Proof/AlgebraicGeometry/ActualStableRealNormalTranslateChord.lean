import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalSides

/-! Simplicity gives strict separation for all nontrivial translates of a chord. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods


theorem no_zero_product {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ} (hc : Continuous F)
    (h : ∀ u ∈ Icc 0 T, F u ≠ 0) : 0 < F 0 * F T := by
  rcases lt_or_gt_of_ne (h 0 ⟨le_rfl,hT⟩) with h₀|h₀ <;>
    rcases lt_or_gt_of_ne (h T ⟨hT,le_rfl⟩) with h₁|h₁
  · exact mul_pos_of_neg_of_neg h₀ h₁
  · obtain ⟨u,hu,he⟩ := intermediate_value_Icc hT hc.continuousOn
      (show (0 : ℝ) ∈ Icc (F 0) (F T) from ⟨h₀.le,h₁.le⟩)
    exact (h u hu he).elim
  · obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hT hc.continuousOn
      (show (0 : ℝ) ∈ Icc (F T) (F 0) from ⟨h₁.le,h₀.le⟩)
    exact (h u hu he).elim
  exact mul_pos h₀ h₁

variable [IsCancelSMul G ℍ] (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U)

include hG hc hv hb in
theorem translated_chord {j : BoundaryWall U} (hn : i ≠ j) {s T : ℝ} (hT : 0 ≤ T)
    (hj : ray o ho i s T ∈ j.val)
    (hs : ∀ (g : G) (u v : ℝ), 0 ≤ u → u < v → v ≤ T → g • ray o ho i s u ≠ ray o ho i s v)
    {g : G} (hg : g ≠ 1) :
    0 < sideValue o ho i s (g • ray o ho i s 0) * sideValue o ho i s (g • ray o ho i s T) := by
  let a := ray o ho i s
  have ha := ray_isometry o ho i s
  have hh : Continuous (fun t => sideValue o ho i s (g • a t)) :=
    (side_cont o ho i s).comp ((isometry_smul ℍ (g : SL(2, ℝ))).continuous.comp ha.continuous)
  apply no_zero_product hT hh
  intro u hu he
  have h₀ : a 0 ∈ U := hc.frontier_subset (i.property.choose_spec.2 (ray_begin o ho i s))
  have h₁ : a T ∈ U := hc.frontier_subset (j.property.choose_spec.2 hj)
  have hmem := hG g _ (hv a ha 0 T h₀ h₁ u (by rwa [uIcc_of_le hT]))
  obtain ⟨v,hv',hh'⟩ := (side_zero o ho i hv s hmem).mp he
  rcases lt_trichotomy u v with ht | ht | ht
  · rcases le_or_gt v T with h|h
    · exact hs g u v hu.1 ht h hh'.symm
    exact after_wall hG o ho i hc hv hb hn hT hj h g u hu.1 ht hh'.symm
  · subst v
    exact hg (IsCancelSMul.right_cancel g 1 (a u) (by rw [one_smul]; exact hh'.symm))
  apply hs g⁻¹ v u hv' ht hu.2
  rw [hh', inv_smul_smul]

end WP.Geometry.HyperbolicGaps.Normal
