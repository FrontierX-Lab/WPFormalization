import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorSection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSurfaceLines

/-! The true mirror-fixed section has regular lifts and vanishing relative cup. -/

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

variable (e : MulAut (Deck G.val))
  (κ : BorderedWP.MarkedRepresentation P L → BorderedWP.MarkedRepresentation P L)
  (hκ : ∀ (r : BorderedWP.MarkedRepresentation P L) b,
    (κ r).val.hom b = reflectingPSL (r.val.hom (e b)))

open Observation WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
local notation "μ" => classReflection e κ hκ
local notation "Λ" => (Fin (pantsDimension g n) → ℝ)
local notation "W₀" => PositiveInternalCuffLengths g n


local notation "A" => intrinsicFN F

theorem halfGap_regular (hu : Regular u x) :
    ContDiffAt ℝ 1 (fun z => halfGap (A) e κ hκ (toMarkedClass (u z))) x := by
  have hm := classReflection_lift e κ hκ hu
  have hk := (intrinsic_smooth F (represented_raw hm)).snd
  have ht := (intrinsic_smooth F (represented_raw hu)).snd
  exact (contDiffAt_const (c := (1 / 2 : ℝ))).smul (hk.sub ht)

theorem midpoint_lift (hu : Regular u x) :
    ∃ y : V → Raw, Regular y x ∧ ∀ z,
      toMarkedClass (y z) = midpoint (A) e κ hκ (toMarkedClass (u z)) :=
  hu.shift_all (A) (halfGap_regular F e κ hκ hu)

theorem midpoint_vanish (h : CuffReversal D e) (hn : 0 < n)
    (he : ∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i)))
    (hy : Regular u' x)
    (hm : ∀ z, toMarkedClass (u' z) = midpoint (A) e κ hκ (toMarkedClass (u z)))
    (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b) (v w : V) :
    surfaceFunctional hy R hp w v = 0 := by
  have ht (z : V) : toMarkedClass (u' z) = toMarkedClass (κ (u' z)) := by
    rw [← classReflection_mk e κ hκ,hm,midpoint_fixed (A) e κ hκ h]
  exact fixed_lines F hn e he (u' := κ ∘ u') (fun z a => hκ (u' z) a)
    hy R hp v w (Eventually.of_forall fun _ => ht _) (Eventually.of_forall fun _ => ht _)

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
