import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreMinimum
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePunctures

/-! The logarithmic ratio descends to the compact surface and vanishes by comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface

open Physical.Liouville ComplexEtale.Pieces.Moving.FibreIntegral
open ComplexEtale.Pieces.Moving.FibreIntegral.Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Z₀" => (ver E 1, ver E Complex.I)
variable {hr} {C} [Smooth C.prestable.projection]

def LocalRatio (x : E) (r : Surface hr C → ℝ) : Prop :=
  ∀ y, ∃ (D : Disk C.prestable.projection) (z : ℂ) (f g : E × ℂ → ℝ),
    z ∈ ball (0 : ℂ) D.r ∧ parametrization hr D z = y ∧
    ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
    Equation Z₀ (asComplex f) (x, z) ∧ Equation Z₀ (asComplex g) (x, z) ∧
      ∀ᶠ w in 𝓝 z, r (parametrization hr D w) = f (x, w) - g (x, w)

namespace LocalRatio

variable {x : E} {r : Surface hr C → ℝ}

theorem continuous (h : LocalRatio x r) : Continuous r := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨D, z, f, g, hz, rfl, hf, hg, _, _, he⟩ := h y
  let e := diskChart hr C D
  have ht : ContinuousAt (fun w : ℂ => f (x, w) - g (x, w)) z :=
    (hf.continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).sub
      (hg.continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
  have hu : ContinuousAt (r ∘ e.symm) z := ht.congr_of_eventuallyEq he
  change ContinuousAt r (e.symm z)
  rw [ContinuousAt, Tendsto, ← e.symm.map_nhds_eq (x := z) hz, Filter.map_map]
  exact hu.tendsto

theorem nonneg (h : LocalRatio x r) (y : Surface hr C) : 0 ≤ r y := by
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn ⟨y, Set.mem_univ _⟩ h.continuous.continuousOn
  refine le_trans ?_ (hp (Set.mem_univ y))
  obtain ⟨D, z, f, g, hz, rfl, hf, hg, h₁, h₂, he⟩ := h p
  rw [he.self_of_nhds]
  apply fibre_minimum hf hg h₁ h₂
  filter_upwards [he] with w hw
  rw [← he.self_of_nhds, ← hw]
  exact hp (Set.mem_univ _)

theorem zero (h : LocalRatio x r) (y : Surface hr C) : r y = 0 := by
  have hn : LocalRatio x (-r) := by
    intro u
    obtain ⟨D, z, f, g, hz, he, hf, hg, h₁, h₂, ht⟩ := h u
    refine ⟨D, z, g, f, hz, he, hg, hf, h₂, h₁, ?_⟩
    filter_upwards [ht] with w hw
    rw [Pi.neg_apply, hw, neg_sub]
  exact le_antisymm (neg_nonneg.mp (hn.nonneg y)) (h.nonneg y)

end LocalRatio

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
