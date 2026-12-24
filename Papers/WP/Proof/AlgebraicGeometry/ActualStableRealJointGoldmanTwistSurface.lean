import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCuffPlane

/-! Single-cuff contraction in arbitrary genus, including separating and loop cuts. -/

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

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

theorem twist_surface (hu : Regular u x) (R : Cut D j)
    (hp : ∀ b ∈ ends R, Peripheral P b) {v : V}
    (hv : ∃ M, velocity hu v = Goldman.tangent F (u x) j + cob (u x) M) (w : V) :
    surfaceFunctional hu R hp v w = fderiv ℝ (cuff D j ∘ (Z₀)) x w := by
  obtain ⟨I, hi⟩ := peripheral_caps hu R hp w
  obtain ⟨K, hk⟩ := peripheral_caps hu R hp v
  rw [← surface_integral hu R hp hi hk]
  exact paired_motion F hu hv R w hi hk

theorem twist_path_surface (hu : Regular u x) (R : Cut D j)
    (hp : ∀ b ∈ ends R, Peripheral P b)
    {γ : ℝ → V} (hγ : γ 0 = x) (hs : ContDiffAt ℝ 1 γ 0)
    (hc : ∀ᶠ t in 𝓝 0, Moves D j ((Z₀) x) ((Z₀) (γ t)) t) (w : V) :
    cuffPairing (intrinsicFN F) (Z₀) x w (deriv γ 0) =
      surfaceFunctional hu R hp (deriv γ 0) w := by
  have ha := (intrinsic_regular F (represented_raw hu)).differentiableAt one_ne_zero
  have ht := twist_derivative (intrinsicFN F) (Z₀) j ha γ hγ
    (hs.differentiableAt one_ne_zero) hc
  exact (cuff_twist _ ha ht w).trans (twist_surface F hu R hp
    (moving_twist F (j := j) hu hγ hs hc) w).symm

include C in
theorem twist_direction_surface (hu : Regular u x)
    (hf : Function.Injective (fderiv ℝ (coords (intrinsicFN F) ∘ (Z₀)) x))
    (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b) {v : V}
    (hv : fderiv ℝ (coords (intrinsicFN F) ∘ (Z₀)) x v = twist j) (w : V) :
    cuffPairing (intrinsicFN F) (Z₀) x w v = surfaceFunctional hu R hp v w := by
  obtain ⟨γ, hγ, hs, hc⟩ := marked_twist_lift F C 1 (represented_raw hu) hf j
  let _ := C.action
  have he : BorderedWP.move P L C 1 ∘ (Z₀) = (Z₀) := funext fun z => one_smul _ _
  rw [he] at hc
  have ha := (intrinsic_regular F (represented_raw hu)).differentiableAt one_ne_zero
  have ht := twist_derivative (intrinsicFN F) (Z₀) j ha γ hγ
    (hs.differentiableAt one_ne_zero) hc
  rw [hf (hv.trans ht.symm)]
  exact twist_path_surface F hu R hp hγ hs hc w

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
