import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceOrders

/-! Green's formula in the actual disk system isolating all charged points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
namespace Surface
namespace Genus
open Vertical Deligne.Sections Deligne.Graph

open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Liouville Physical.Liouville.Puncture Physical.Boundary
open WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.Representation
open Pieces.Moving Pieces.Moving.FibreIntegral MeasureTheory Set InnerProductSpace Laplacian
open scoped Real

variable {g n m : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily K₀ g n} [Smooth C.prestable.projection]
    {R : CofiniteSurfaceGroup} {P : FN.PeripheralSystem R.val m}
    (ρ : MarkedRepresentation P 0)
    (K : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage ρ))
    (D : Disk C.prestable.projection) {z : ℂ}
attribute [local instance] Deligne.Adjunction.separated
local notation "M" => Deligne.Adjunction.atlas C
local notation "W" q:max => ActualRelativeCanonicalModuleFrame.originalOpen (M q)
local notation "φ" D:max => areaLog (K ∘ parametrization hr D)

variable {j : C.prestable.curve} (B : SignedDegree.Differential (Deligne.Adjunction.atlas C) j)
local notation "ψ" D:max => (logValue (value D j) - φ D)

variable (S : System (Drop.forget hr) C) (hs : S.Isolates (sites ρ K B))

variable (k : Fin S.size)
local notation "E" => S.disk k
local notation "c₀" => Disk.point E 0
local notation "χ" => S.weight k k
local notation "d₀" => Disk.atPoint B c₀
local notation "m₀" => order ρ K B c₀

include hs

theorem regular_off (hz : z ∈ ball 0 (E).r) (hn : z ≠ 0) :
    AnalyticAt ℂ (value E j) z ∧ value E j z ≠ 0 ∧
      ContDiffAt ℝ ∞ (φ E) z ∧ Δ (φ E) z = 4 * Real.exp ((φ E) z) := by
  have hu : ⊤ ≤ (E).point z ⁻¹ᵁ W j := away_frame E hr B hz
    fun a he => hn (hs k z (ball_subset_closedBall hz) (Or.inl ⟨a, he.symm⟩))
  exact ⟨value_analytic hr hz hu, (value_scale hr hz hu).2,
    (density_regular ρ K E hz fun a he => hn (hs k z (ball_subset_closedBall hz)
      (Or.inr ⟨a, he.symm⟩))).self_of_nhds⟩

theorem center_case :
    (m₀ = d₀ ∧ ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (φ E) z) ∨
    (m₀ = (d₀ : ℝ) + 1 ∧ ∃ r > 0, CompleteDisk r (φ E)) := by
  have h₀ : (0 : ℂ) ∈ ball 0 (E).r := mem_ball_self (E).pos
  by_cases hm : ∀ a, c₀ ≠ cuspPoint ρ K a
  · exact Or.inl ⟨by rw [order, extra_zero ρ K hm]; simp,
      (density_regular ρ K E h₀ hm).mono fun _ h => h.1⟩
  push Not at hm
  obtain ⟨i, hi⟩ := hm
  right
  refine ⟨?_, (E).r / 2, half_pos (E).pos, density_cusp ρ K E h₀ hi, ?_⟩
  · rw [order, hi, extra_one]
    simp
  intro y hy hn
  exact (regular_off ρ K B S hs k (closedBall_subset_ball (half_lt_self (E).pos) hy) hn).2.2

theorem disk_formula :
    IntegrableOn (ψ E) (tsupport χ) ∧
      (∫ z, χ z * Real.exp ((φ E) z)) / π = (∫ z, (ψ E) z * Plane.dd χ z) + m₀ := by
  have hw : FibreIntegral.Test χ := ⟨S.weight_smooth k k, S.weight_compact k⟩
  have hm : m₀ = 0 ∨ χ =ᶠ[𝓝 0] 1 := by
    by_cases h : c₀ ∈ sites ρ K B
    · exact Or.inr (hs.weight h)
    exact Or.inl (order_support _ _ _ h)
  apply local_formula hw hm (normal_expression E hr B) (center_case ρ K B S hs k)
  intro y hy hn
  have h₀ : y ∈ ball 0 (E).r := ball_subset_ball (E).small_lt.le (S.weight_inner k hy)
  filter_upwards [isOpen_ball.eventually_mem h₀, eventually_ne_nhds hn] with v hv hv'
  exact regular_off ρ K B S hs k hv hv'

end Genus
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
