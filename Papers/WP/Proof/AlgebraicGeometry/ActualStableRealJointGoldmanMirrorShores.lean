import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorPhysical
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorClass

/-! Physical reflection in a common lift of both shores of one cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.ScreenedFiniteCap WPSource

namespace Physical.Holonomy.Goldman.Periods.Reflection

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
local notation "SL₂" => SL(2, ℝ)
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u
local notation "Z₁" => BorderedWP.toMarkedClass ∘ u'
local notation "J₀" => UpperHalfPlane.J

open WP.Geometry.HyperbolicModel.Axial Classification WP.Geometry.HyperbolicCollar
open WP.V5.Local.CoreMarking
open scoped UpperHalfPlane

open scoped Pointwise

theorem carry_shores {e : MulAut (Deck G.val)}
    (T : ℍ ≃ₜ ℍ) (hT : ∀ a : Word, ∀ z, T ((a : PSL2) • z) = (e a : PSL2) • T z)
    {X Y : Set ℍ} (hx : T '' X = X) (hy : T '' Y = Y) {a : Word}
    (ha : (fun z : ℍ => (a : PSL2) • z) '' X = Y) :
    (fun z : ℍ => (e a : PSL2) • z) '' X = Y := by
  rw [← hx,image_image]
  have he : (fun z : ℍ => (e a : PSL2) • T z) = T ∘ fun z : ℍ => (a : PSL2) • z :=
    funext fun z => (hT a z).symm
  rw [he,Set.image_comp,ha,hy]

theorem mirror_shores {e : MulAut (Deck G.val)}
    (T : ℍ ≃ₜ ℍ) (hT : ∀ a : Word, ∀ z, T ((a : PSL2) • z) = (e a : PSL2) • T z)
    (ha : e (D.axis j).deck = (D.axis j).deck⁻¹)
    (hl : T '' componentRegion (D.axis j) (D.sides j).left =
      componentRegion (D.axis j) (D.sides j).left)
    (hr : T '' componentRegion (D.axis j) (D.sides j).right =
      componentRegion (D.axis j) (D.sides j).right)
    {ρ σ r s : Raw}
    (hρ : ∀ a, r.val.hom a = reflectingPSL (ρ.val.hom (e a)))
    (hσ : ∀ a, s.val.hom a = reflectingPSL (σ.val.hom (e a)))
    {t : ℝ} (ht : BorderedWP.PhysicalTwistRelation D j ρ σ t) :
    BorderedWP.PhysicalTwistRelation D j r s (-t) := by
  refine mirror_physical e ha (fun b hb => carry_shores T hT hl hl (a := b) hb)
    (fun b hb => carry_shores T hT hr hr (a := b) hb) ?_ hρ hσ ht
  intro S
  let X := componentRegion (D.axis j) (D.sides j).left
  let Y := componentRegion (D.axis j) (D.sides j).right
  have hs : e S.stableLetter • X = Y := carry_shores T hT hl hr (a := S.stableLetter) S.sideImage
  have hs' : S.stableLetter • X = Y := S.sideImage
  change (S.stableLetter⁻¹ * e S.stableLetter) • X = X
  rw [mul_smul,hs,← hs',inv_smul_smul]

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
