import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCentredSurface

/-! Regularity of the mirror-centred cuff coordinates on represented families. -/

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


theorem centred_smooth (h : CuffReversal D e) (hu : Regular u x) :
    ContDiffAt ℝ 1 (coords (centredFN (intrinsicFN F) e κ hκ) ∘ (Z₀)) x := by
  let B := centredFN (intrinsicFN F) e κ hκ
  have hl : ContDiffAt ℝ 1 (fun t => (B.chart ((Z₀) t)).val.1) x := by
    apply contDiffAt_pi.mpr
    intro i
    have he : (fun t => (B.chart ((Z₀) t)).val.1 i) = cuff D i ∘ (Z₀) :=
      funext fun t => chart_length B ((Z₀) t) i
    rw [he]
    exact (represented_raw hu).cuff_regular F i
  have ht : ContDiffAt ℝ 1 (fun t => (B.chart ((Z₀) t)).val.2) x := by
    change ContDiffAt ℝ 1 (fun t => raw (centredFN (intrinsicFN F) e κ hκ) ((Z₀) t)) x
    simp only [centred_raw (intrinsicFN F) e κ hκ h]
    exact (halfGap_regular F e κ hκ hu).neg
  exact split_smooth hl ht

theorem centred_represented (h : CuffReversal D e) (hm : Represented m x) :
    ContDiffAt ℝ 1 (coords (centredFN (intrinsicFN F) e κ hκ) ∘ m) x := by
  obtain ⟨y,hy,he⟩ := hm
  apply (centred_smooth F e κ hκ h hy).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  simp only [Function.comp_apply, hz]

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
