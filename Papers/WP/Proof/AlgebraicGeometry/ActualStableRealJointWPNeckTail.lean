import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCuspCorridor
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeepTail
import Papers.WP.Proof.Geometry.ParabolicNormalizer

/-! A loop in a sufficiently deep end cannot have hyperbolic monodromy. -/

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
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicThin
open WP.V5.Local.ConformalWitness.FiniteCuspCap
local notation "SL₂" => SL(2, ℝ)

theorem no_hyperbolic_tail (c : Γ) (hc : 2 < |Matrix.trace c.val.val|)
    (b : primitiveParabolics Γ) {r : ℝ} (hr : r ≤ 1 / 4)
    (u : ℝ → ℍ) (hu : Continuous u) (he : u 1 = (c : SL₂) • u 0)
    (hp : ∀ t, π₀ (u t) ∈ cuspRegion Γ r b.val) : False := by
  obtain ⟨z,hz,heq⟩ := hp 0
  obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ z (u 0)).mp heq
  let v (t : ℝ) := (a.val)⁻¹ • u t
  have hv : ∀ t, π₀ (v t) ∈ cuspRegion Γ r b.val := by
    intro t
    change π₀ ((a⁻¹ : Γ) • u t) ∈ _
    rw [OrbitSurface.projection_smul]
    exact hp t
  have h₀ : v 0 = z := by unfold v; rw [← ha]; exact inv_smul_smul _ _
  have h₁ := CuspLoop.stay Γ b hr v ((isometry_smul ℍ _).continuous.comp hu) hv
    (h₀.symm ▸ hz) 1
  let p := a⁻¹ * c * a
  have ht : 2 < |Matrix.trace p.val.val| := by
    change 2 < |Matrix.trace (inFrame a.val c.val).val|
    rwa [trace_inFrame]
  have hw : (p : SL₂) • z ∈ displacementRegion b.val r := by
    change ((a.val)⁻¹ * c.val * a.val) • z ∈ _
    rw [mul_smul, mul_smul, show a.val • z = u 0 from ha, ← he]
    exact h₁
  obtain ⟨n,hn⟩ := parabolic_identification_is_power Γ b.val b.property.1
    b.property.2.1 b.property.2.2 r hr p _ hz hw
  apply not_commute_conjugate_parabolic_hyperbolic Γ p b.val ht b.property.2.1 b.property.1
  have hcomm : Commute b.val p := hn.symm ▸ (Commute.refl b.val).zpow_right n
  rw [← hcomm.eq,mul_assoc,mul_inv_cancel,mul_one]

theorem cusp_exclusion (c : Γ) (hc : 2 < |Matrix.trace c.val.val|)
    (a : ParabolicCuspClass Γ) :
    ∃ U ∈ 𝓝 (newPoint Γ a), ∀ u : ℝ → ℍ, Continuous u →
      u 1 = (c : SL₂) • u 0 → (∀ t, oldPoint Γ (π₀ (u t)) ∈ U) → False := by
  induction a using Quotient.inductionOn with
  | _ b =>
    let r := min (fillCut / 2) (1/4)
    have hr : 0 < r := lt_min (half_pos fillCut_pos) (by norm_num)
    have hr' : r < fillCut := (min_le_left _ _).trans_lt (half_lt_self fillCut_pos)
    refine ⟨_, (tail_basis Γ _ _).mpr ⟨r,hr,hr',Subset.rfl⟩, ?_⟩
    intro u hu he hp
    apply no_hyperbolic_tail Γ c hc b (r := r) (min_le_right _ _) u hu he
    intro t
    rcases hp t with ⟨q,hq,heq⟩ | h
    · rw [cuspClassRegionAt_mk] at hq
      exact Sum.inl.inj heq ▸ hq
    exact False.elim (Sum.inl_ne_inr h)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
