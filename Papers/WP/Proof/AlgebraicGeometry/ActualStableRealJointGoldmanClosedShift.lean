import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMarkedCut

/-! The conjugation term of a bar cocycle governs primitive changes along deck translates. -/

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


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
variable {R : CofiniteSurfaceGroup}
local notation "Word" => Deck R.val
variable (f : Deck R.val → Deck R.val → ℝ)
  (hf : ∀ a b c, barBoundary f a b c = 0)


def shiftTerm (t a : Word) := f t a - f (t * a * t⁻¹) t

include hf

theorem shift_mul (s t a : Word) :
    shiftTerm f (s * t) a = shiftTerm f t a + shiftTerm f s (t * a * t⁻¹) := by
  let b := t * a * t⁻¹
  let c := s * b * s⁻¹
  have hb : b * t = t * a := by dsimp only [b]; group
  have hc : c * s = s * b := by dsimp only [c]; group
  have he : s * t * a * (s * t)⁻¹ = c := by dsimp only [c,b]; group
  have h := hf s t a
  have h' := hf c s t
  have h'' := hf s b t
  rw [barBoundary] at h h' h''
  rw [hc] at h'
  rw [hb] at h''
  unfold shiftTerm
  rw [he]
  change f _ _ - f c _ = f t a - f b t + (f s b - f c s)
  linarith

theorem shift_pair (t a b : Word) :
    shiftTerm f t a + shiftTerm f t b - shiftTerm f t (a * b) =
      f a b - f (t * a * t⁻¹) (t * b * t⁻¹) := by
  let p := t * a * t⁻¹
  let q := t * b * t⁻¹
  have hp : p * t = t * a := by dsimp only [p]; group
  have hq : q * t = t * b := by dsimp only [q]; group
  have he : t * (a * b) * t⁻¹ = p * q := by dsimp only [p,q]; group
  have h := hf t a b
  have h' := hf p t b
  have h'' := hf p q t
  rw [barBoundary] at h h' h''
  rw [hp] at h'
  rw [hq] at h''
  unfold shiftTerm
  rw [he]
  change f t a - f p t + (f t b - f q t) - (f t (a*b) - f (p*q) t) = f a b - f p q
  linarith

theorem shift_inverse (t a : Word) :
    shiftTerm f t a + shiftTerm f t a⁻¹ = f a a⁻¹ - f (t * a * t⁻¹) (t * a⁻¹ * t⁻¹) := by
  have h := shift_pair f hf t a a⁻¹
  have ht := hf t 1 t
  simp only [barBoundary,mul_one,one_mul] at ht
  have he : shiftTerm f t 1 = 0 := by
    rw [shiftTerm,mul_one,mul_inv_cancel]
    linarith
  rwa [mul_inv_cancel,he,sub_zero] at h

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
