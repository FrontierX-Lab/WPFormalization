import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceDensity

/-! The logarithmic norm of a differential agrees on actual overlaps. -/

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

theorem norm_move (E : Disk C.prestable.projection) {w : ℂ}
    (hz : z ∈ ball 0 D.r) (hw : w ∈ ball 0 E.r) (he : D.point z = E.point w)
    (ho : ∀ i, D.point z ≠ cuspPoint ρ K i) (hu : ⊤ ≤ D.point z ⁻¹ᵁ W j) :
    (ψ D) z = (ψ E) w := by
  have h₀ : z ∈ D.overlap E := ⟨hz, w, hw, he⟩
  have ht := D.transfer_eq E hz hw he
  have hp : ∀ᶠ y in 𝓝 z, K (parametrization hr D y) =
      K (parametrization hr E (D.transfer E y)) := by
    filter_upwards [(D.overlap_open E).eventually_mem h₀] with y hy
    exact congrArg K (Surface.ext ((param_point hr D hy.1).trans
      ((D.moves E hy).2.trans (param_point hr E (D.moves E hy).1).symm)))
  have ha : Real.exp ((φ D) z) =
      Real.exp ((φ E) (D.transfer E z)) * Complex.normSq (deriv (D.transfer E) z) := by
    refine area_change (Diffeomorph.refl _ _ _) (fun p => ⟨p, rfl⟩)
      (fun p => ⟨p, rfl⟩) (uniformized_disk hr K E (D.moves E h₀).1)
      ?_ (D.transfer_analytic E h₀) (disk_deriv D E h₀) hp
    rw [ht]
    exact (old_iff ρ K E hw).mpr (by rwa [← he])
  rw [ht] at ha
  rw [he] at hu
  have h₁ := (Complex.normSq_pos.mpr (disk_deriv D E h₀)).ne'
  have h₂ := (Complex.normSq_pos.mpr (value_scale hr hw hu).2).ne'
  have hb := congrArg Real.log ha
  rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' h₁, Real.log_exp] at hb
  rw [Pi.sub_apply, Pi.sub_apply, logValue, logValue, value_transfer hr hz hw he hu,
    Complex.normSq_mul, Real.log_mul h₂ h₁, hb]
  ring

end Genus
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
