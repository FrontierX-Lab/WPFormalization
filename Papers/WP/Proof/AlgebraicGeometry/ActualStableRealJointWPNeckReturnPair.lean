import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckOrdinaryReturns
import Papers.WP.Proof.Local.T0.PSLPositiveFrame
import Papers.WP.Proof.Geometry.RealMatrixCentralizer

/-! Two noncommuting returns determine a unique simultaneous projective alignment. -/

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

open WP.Geometry.HyperbolicThin WP.V5.RootedHolonomy.PositiveFrame
local notation "β" => Deck (Subtype.val (actualWPReference g n h))

private theorem scalar_projection (A : SL₂) (h : A 0 0 = A 1 1 ∧ A 0 1 = 0 ∧ A 1 0 = 0) :
    project A = 1 := by
  have ha := A.property
  rw [Matrix.det_fin_two,h.1,h.2.1] at ha
  have hh : (A 1 1 - 1) * (A 1 1 + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hh with h₀|h₀
  · have he : A = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h.1,h.2.1,h.2.2,sub_eq_zero.mp h₀]
    rw [he,map_one]
  have he : A = -1 := by
    ext i j
    have ht : A 1 1 = -1 := by linarith
    fin_cases i <;> fin_cases j <;> simp [h.1,h.2.1,h.2.2,ht]
  rw [he,project_neg,map_one]

theorem pair_centralizer (ρ : Raw) {a b : β} (hab : ¬Commute a b) (k : PSL2)
    (ha : Commute k (ρ.val.hom a)) (hb : Commute k (ρ.val.hom b)) : k = 1 := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective k
  refine scalar_projection A ?_
  by_contra hn
  have hC (d : β) (hd : Commute (project A) (ρ.val.hom d)) : Commute A (lift ρ d).val := by
    have h₀ := abs_trace_ge_two_of_mem (Δ ρ) _ (lift ρ d).property
    refine commute_of_project_commute A _ (fun he => ?_) ?_
    · rw [he,abs_zero] at h₀
      norm_num at h₀
    have hp : project (lift ρ d).val = ρ.val.hom d := by
      apply pslToIsometryHom_injective
      apply IsometryEquiv.ext
      exact lift_smul ρ d
    rwa [hp]
  have hs : A 0 0 ≠ A 1 1 ∨ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 := by
    by_contra! he
    exact hn he
  apply hab
  apply (lift ρ).injective
  rw [map_mul,map_mul]
  apply Subtype.ext
  apply Subtype.ext
  exact matrices_commute_of_common_nonscalar A.val (lift ρ a).val.val (lift ρ b).val.val
    hs (congrArg Subtype.val (hC a ha).eq) (congrArg Subtype.val (hC b hb).eq)

theorem pair_conjugator (ρ : Raw) {a b : β} (hab : ¬Commute a b) (k k' : PSL2)
    (ha : k * ρ.val.hom a * k⁻¹ = k' * ρ.val.hom a * k'⁻¹)
    (hb : k * ρ.val.hom b * k⁻¹ = k' * ρ.val.hom b * k'⁻¹) : k = k' := by
  have he (d : β) (hd : k * ρ.val.hom d * k⁻¹ = k' * ρ.val.hom d * k'⁻¹) :
      Commute (k'⁻¹ * k) (ρ.val.hom d) := by
    change _ * _ = _ * _
    calc
      _ = k'⁻¹ * (k * ρ.val.hom d * k⁻¹) * k := by group
      _ = _ := by rw [hd]; group
  exact (inv_mul_eq_one.mp (pair_centralizer h ρ hab _ (he _ ha) (he _ hb))).symm

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
