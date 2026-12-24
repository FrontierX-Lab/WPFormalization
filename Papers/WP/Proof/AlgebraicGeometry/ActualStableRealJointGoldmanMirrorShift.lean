import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorCuff

/-! Reverse the entire physical twist fibre without assuming a symmetric origin. -/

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

open Observation

local notation "μ" => classReflection e κ hκ
local notation "I₀" => Fin (pantsDimension g n)
local notation "Λ" => (Fin (pantsDimension g n) → ℝ)

theorem raw_mirror_shift (h : CuffReversal D e) (q : X₀) (s : Λ) :
    raw F (μ (shift F q s)) = raw F (μ q) - s := by
  let w := fun (S : Finset I₀) (k : I₀) => if k ∈ S then s k else 0
  have he (S : Finset I₀) : raw F (μ (shift F q (w S))) = raw F (μ q) - w S := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show w ∅ = 0 by funext k; simp [w],shift_zero,sub_zero]
    | @insert k S hk ih =>
      have ht : w (insert k S) = Function.update (w S) k (w S k + s k) := by
        funext i
        by_cases hi : i = k
        · simp [w,hi,hk]
        simp [w,hi]
      have hh := reflection_move F e κ hκ h (move_step F q (w S) k (s k))
      funext j
      rw [ht]
      conv_lhs => rw [raw,hh]
      simp only [ih,Pi.sub_apply]
      by_cases hj : j = k
      · simp [hj]
        ring
      simp [hj]
  simpa [w] using he Finset.univ

theorem mirror_shift (h : CuffReversal D e) (q : X₀) (s : Λ) :
    μ (shift F q s) = shift F (μ q) (-s) := by
  apply F.chart.injective
  apply Subtype.ext
  apply Prod.ext
  · funext j
    rw [chart_length,chart_length,reflection_cuff F e κ hκ h,← chart_length,shift_chart,
      ← chart_length,shift_chart,chart_length,chart_length,reflection_cuff F e κ hκ h]
  change raw F (μ (shift F q s)) = _
  rw [raw_mirror_shift F e κ hκ h,shift_chart,sub_eq_add_neg]

include F in
theorem mirror_logs (h : CuffReversal D e) (q : X₀) :
    logs D q = logs D (μ q) := by
  funext j
  exact congrArg Real.log (reflection_cuff F e κ hκ h q j).symm

theorem raw_mirror_sum (h : CuffReversal D e) {q r : X₀}
    (he : logs D q = logs D r) : raw F (μ q) + raw F q = raw F (μ r) + raw F r := by
  have ht := raw_mirror_shift F e κ hκ h q (raw F r - raw F q)
  rw [shift_gap F q r he] at ht
  rw [ht]
  abel

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
