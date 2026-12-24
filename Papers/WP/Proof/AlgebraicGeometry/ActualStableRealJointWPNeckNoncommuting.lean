import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPrimitiveBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLargeShift
import Papers.WP.Proof.Geometry.HyperbolicCoincidentPrimitiveClasses

/-! Two noncommuting based loops of uniformly bounded length in each thick part. -/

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



open Metric WP.Geometry.HyperbolicMargulis
local notation "SL₂" => SL(2, ℝ)
local notation "o₀" => UpperHalfPlane.I

open OrbitSurface WP.Geometry.HyperbolicCusps ConvexDomain
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)

open Axial.PrimitiveRoots FreeLoops

private theorem basic_primitive {Γ : Subgroup SL₂} {c : Γ} (hc : basicMotion Γ c) :
    ∀ d : Γ, ∀ m : ℕ, 2 ≤ m → d ^ m ≠ c :=
  hc.elim (fun h => h.2.2) (fun h => h.2)

theorem basic_ne {Γ : Subgroup SL₂} {c : Γ} (hc : basicMotion Γ c) : c ≠ 1 :=
  fun he => basic_primitive hc 1 2 le_rfl (by simp [he])

theorem basic_rigid {Γ : Subgroup SL₂} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {c d : Γ}
    (hc : basicMotion Γ c) (hd : basicMotion Γ d) (e : Commute c d) (z : ℍ) :
    dist z (c • z) = dist z (d • z) := by
  have h₀ : ∃ n : ℤ, d = c ^ n := by
    rcases hc with hp | ⟨ht,hp⟩
    · exact (primitive_parabolic_centralizer Γ _ hp.1 hp.2.1 hp.2.2 _).mp e.symm
    exact (commute_iff_zpow_of_primitive_root Γ _ _ ht hp 1 (by simp) (by simp) _).mp e.symm
  obtain ⟨k,hk⟩ := h₀
  rcases eq_or_inv_of_primitive_zpow _ _ (basic_primitive hd) k hk with he|he
  · rw [he]
  rw [he]
  have heq : dist (c • z) (c • c⁻¹ • z) = dist z (c⁻¹ • z) :=
    (isometry_smul ℍ c.val).dist_eq _ _
  rw [smul_inv_smul,dist_comm] at heq
  exact heq

theorem noncommuting_bound (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℝ, ∀ (ρ : Raw) (C : Physical.Object g n) (_ : Smooth C.prestable.projection)
      (_ : UniformizedBy h C ρ) (z : ℍ), (∀ c : Δ ρ, c ≠ 1 → δ ≤ dist z (c • z)) →
      ∃ c d : Δ ρ, ¬ Commute c d ∧ dist z (c • z) ≤ B ∧ dist z (d • z) ≤ B := by
  obtain ⟨D,hD⟩ := bounded_primitive h hn
  obtain ⟨R,hR⟩ := greater_displacement hd D
  refine ⟨max D (R + D + R),fun ρ C hs e z hz => ?_⟩
  obtain ⟨c,hc,hc'⟩ := hD ρ C hs e z
  obtain ⟨y,hy,hy'⟩ := hR c.val z (hz c (basic_ne hc))
  obtain ⟨d,h₀,h₁⟩ := hD ρ C hs e y
  refine ⟨c,d,fun h => hy'.not_ge ((basic_rigid hc h₀ h y).trans_le h₁),
    hc'.trans (le_max_left _ _),le_max_of_le_right ((dist_triangle4 z y (d • y) _).trans ?_)⟩
  have hh : dist (d • y) (d • z) = dist y z := (isometry_smul ℍ d.val).dist_eq _ _
  exact add_le_add (add_le_add ((dist_comm _ _).trans_le (mem_closedBall.mp hy)) h₁)
    (hh.trans_le (mem_closedBall.mp hy))

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
