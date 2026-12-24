import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutRecharts

/-! The surface pairing commutes with real chart transitions and is unique on the quotient. -/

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
  {D : ReferencePants G P g} (F : ClassicalFNCoordinates D 0)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P 0 M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P 0
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P 0
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P 0}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P 0}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


open WP.V5.Local.ConformalWitness.ScreenedFiniteCap


open Reflection Filling.Developing.Mirror
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal


open Surgery


theorem surface_change (hn : 0 < n) (R : Cut D j)
    (hp : ∀ b ∈ ends R, ForwardEnd P b) (hl : (ends R).length = n)
    {φ : V → V} (hφ : ContDiffAt ℝ 1 φ x) (hu : Regular u (φ x)) (v w : V) :
    surfaceFunctional (hu.comp hφ rfl) R (fun a ha => (hp a ha).peripheral) w v =
      surfaceFunctional hu R (fun a ha => (hp a ha).peripheral)
        (fderiv ℝ φ x w) (fderiv ℝ φ x v) := by
  have he (a : V) : velocity (hu.comp hφ rfl) a = velocity hu (fderiv ℝ φ x a) := by
    funext b
    have hd := (hφ.differentiableAt one_ne_zero).hasFDerivAt
    have h₀ : φ (Liouville.ray x a 0) = φ x := by rw [ray_zero]
    have ht : HasDerivAt (φ ∘ Liouville.ray x a) (fderiv ℝ φ x a) 0 := by
      apply HasFDerivAt.comp_hasDerivAt _ _ (ray_derivative _ _ _)
      rwa [ray_zero]
    exact (velocity_along (hu.comp hφ rfl) (Liouville.ray x a)
      (ray_zero _ _) (ray_derivative _ _ _) b).unique (velocity_along hu _ h₀ ht b)
  obtain ⟨z,hz,hs⟩ := pointed_surface hn hu R hp hl (fderiv ℝ φ x v) (fderiv ℝ φ x w)
  have hz' : cup ((u ∘ φ) x) (velocity (hu.comp hφ rfl) v) (velocity (hu.comp hφ rfl) w) =
      diff z := by rw [he,he]; exact hz
  rw [hs,surface_all_ends (hu.comp hφ rfl) R hp hl v w hz',he,he]
  rfl

include F C in
theorem surface_quotient [Countable (MappingClass P M)] (hn : 0 < n)
    (hP : ∀ b, PositiveParabolicPSL (P.generator b : PSL2)) (R : Cut D j)
    (hp : ∀ b ∈ ends R, ForwardEnd P b) (hl : (ends R).length = n)
    {u' : V → Raw} (hu : Regular u x) (hu' : Regular u' x)
    (hm : ∀ᶠ z in 𝓝 x, forgetMarking P 0 (toMarkedClass (u z)) =
      forgetMarking P 0 (toMarkedClass (u' z))) (v w : V) :
    surfaceFunctional hu R (fun a ha => (hp a ha).peripheral) w v =
      surfaceFunctional hu' R (fun a ha => (hp a ha).peripheral) w v := by
  obtain ⟨H,e,ho,hH,he,h⟩ := cuff_reversal D
  let κ : Raw → Raw := fun r => ⟨_,reversal_admissible P H e hH ho he r⟩
  have hκ (r : Raw) (b) : (κ r).val.hom b = reflectingPSL (r.val.hom (e b)) := rfl
  choose A ha hc using fun k => marked_cut D k hP
  rw [pointed_recut hn hu R hp hl (A j) (ha j) (hc j),
    pointed_recut hn hu' R hp hl (A j) (ha j) (hc j),
    ← all_surface F e κ hκ h he A ha hc (j := j) hu v w,
    ← all_surface F e κ hκ h he A ha hc (j := j) hu' v w]
  exact all_unique F C e κ hκ h he A ha hc j hu hu' hm v w

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
