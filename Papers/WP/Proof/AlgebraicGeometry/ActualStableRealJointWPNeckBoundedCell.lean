import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDeepPowers

/-! Bounded noncommuting returns prevent escape in a marked Dirichlet cell. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicDirichlet Axial Axial.Classification Axial.AxisClassification
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
variable {Γ Λ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

open WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG
local notation "o" => UpperHalfPlane.I

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)

theorem second_word (τ : Raw) (t : Fin n) : ∃ b : γ, ¬ Commute ((P₀).generator t) b := by
  by_contra! hn
  apply deck_not_isCyclic_of_finite_area (actualWPReference g n h).val
    (actualWPReference g n h).property.2
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨(P₀).generator t, top_unique (fun b _ => ?_)⟩
  have ha : lift τ ((P₀).generator t) ∈ primitiveParabolics (Δ τ) := (word τ t).property
  have hc : Commute (lift τ b) (lift τ ((P₀).generator t)) := (hn b).symm.map (lift τ)
  obtain ⟨k, hk⟩ := (primitive_parabolic_centralizer (Δ τ) _ ha.1 ha.2.1 ha.2.2 _).mp hc
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, (lift τ).injective (by rw [map_zpow, hk])⟩

variable {I : Type} (l : Ultrafilter I) {u : I →
    BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (hu : Tendsto u (l : Filter I) (𝓝 τ))
local notation "L" => (l : Filter I)

include hu in
theorem bounded_cell (z : I → ℍ)
    (hz : ∀ᶠ j in L, z j ∈ dirichletCell (Δ(u j)) o)
    (B : ℝ) (hw : ∀ᶠ j in L, ∃ a b : γ, ¬ Commute a b ∧
      dist (z j) ((u j).val.hom a • z j) ≤ B ∧ dist (z j) ((u j).val.hom b • z j) ≤ B) :
    ∃ x, Tendsto z L (𝓝 x) := by
  by_contra hf
  have hp : 0 < Real.sinh (1 / 4) := Real.sinh_pos_iff.mpr (by norm_num)
  have hr : 0 < 2 * Real.arsinh (Real.sinh (1 / 4) / Real.exp B) :=
    mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (by positivity))
  obtain ⟨j, ⟨c, hc, ht⟩, a, b, hab, ha, hb⟩ := ((escape_thin l hu o z hz hf hr).and hw).exists
  rw [← lift_smul] at ha hb
  obtain ⟨k, hk⟩ := deep_powers hc ht _ ha
  obtain ⟨m, hm⟩ := deep_powers hc ht _ hb
  apply hab
  apply (lift (u j)).injective
  rw [map_mul, map_mul, hk, hm, ← zpow_add, ← zpow_add, add_comm]


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
