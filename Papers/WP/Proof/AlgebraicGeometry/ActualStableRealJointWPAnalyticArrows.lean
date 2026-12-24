import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNObjects
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMarkingExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMarkedModuli

/-! Pointed analytic arrows between algebraic curves. -/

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

variable {C} {C' : StableMarkedCurveFamily G₀ g n} (a : C ⟶ C')


open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods.Filling
variable [Smooth C.prestable.projection] [Smooth C'.prestable.projection]
local notation "P₁" => actualWPPeripheral g n hr
variable (ρ σ : MarkedRepresentation (actualWPPeripheral g n hr) 0)

def PointedEquiv (Y Z : StableMarkedCurveFamily G₀ g n)
    [Smooth Y.prestable.projection] [Smooth Z.prestable.projection] :=
  {e : Surface hr Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface hr Z //
    ∀ j, e (marked hr j) = marked hr j}

def analytify : PointedEquiv hr C C' := ⟨analyticTransport hr a, transport_marked hr a⟩

theorem UniformizedBy.equivalent (h : UniformizedBy hr C ρ) (h' : UniformizedBy hr C' σ) :
    toModuli ρ = toModuli σ ↔ Nonempty (PointedEquiv hr C C') := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨k, hk⟩ := h'
  rw [actual_moduli_iff hr]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨⟨f.trans (e.trans k.symm), fun j => ?_⟩⟩
    change k.symm (e (f (marked hr j))) = marked hr j
    rw [hf, he, ← hk, k.symm_apply_apply]
  rintro ⟨⟨e, he⟩⟩
  refine ⟨f.symm.trans (e.trans k), fun j => ?_⟩
  change k (e (f.symm (markedCentre ρ j))) = markedCentre σ j
  rw [← hf, f.symm_apply_apply, he, hk]

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
