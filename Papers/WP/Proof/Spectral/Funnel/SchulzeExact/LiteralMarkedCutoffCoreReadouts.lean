import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralMarkedCutoffDistance
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteStableEndCutoff
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualWaistRadialPlateaus

/-! The original marked cutoff is the same displacement profile
through positive waists and the actual limiting cusp. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel Axial Classification CyclicCoordinates AxisClassification ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.UniformCusps WP.V5.Spectral.ActualFilledNormal

/-- On the genuine convex core the actual signed waist coordinate is
the negative absolute displacement readout, including at the wall. -/
theorem literal_positive_marked_cutoff_core_coordinate
    (s : ℝ≥0) (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (hLen : translationLength A = s)
    (C : Set ℍ) (hconv : GeodesicallyConvex C) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) (k : ℝ) (hk : |k| = s)
    (hSide : ∀ x : ℍ, x ∈ wallOutside C o ho i ↔ 0 < k*(coordinates A hA x).1)
    (x : ℍ) (hx : x ∈ C) :
    k * (coordinates A hA x).1 = -literalMarkedAreaOfDisplacement s (dist x (A • x)) := by
  let v := (coordinates A hA x).1
  have hK : k*v ≤ 0 := by
    apply le_of_not_gt
    intro h
    have hOut := (hSide x).mpr h
    exact (not_lt_of_ge (wall_inside_nonneg C hconv o ho i x hx)) hOut
  rw [literal_positive_marked_areaOfDisplacement s A hA hLen x]
  change k*v = -((s : ℝ)*|v|)
  rw [← hk,← abs_mul,abs_of_nonpos hK,neg_neg]

/-- A compact waist bound and one fixed physical transition depth
control the support of the exact positive marked displacement profile. -/
theorem literal_positive_marked_cutoff_core_profile
    (s : ℝ≥0) (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (hLen : translationLength A = s) (a b D : ℝ) (hba : b < a) (hD : (s : ℝ) + a ≤ D)
    (C V : Set ℍ) (hconv : GeodesicallyConvex C) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) (k : ℝ) (hk : |k| = s)
    (hSide : ∀ x : ℍ, x ∈ wallOutside C o ho i ↔ 0 < k*(coordinates A hA x).1)
    (hCoverage : ∀ x ∈ C, (s : ℝ) * |(coordinates A hA x).1| < a → x ∈ V)
    (x : ℍ) (hx : x ∈ C) :
    let f := physicalEndExteriorCutoff (-a) (-b)
    let d := dist x (A • x)
    f (k * (coordinates A hA x).1) = f (-literalMarkedAreaOfDisplacement s d) ∧
      (f (-literalMarkedAreaOfDisplacement s d) ≠ 0 → x ∈ V ∧ d ≤ D) := by
  dsimp only
  refine ⟨congrArg (physicalEndExteriorCutoff (-a) (-b))
    (literal_positive_marked_cutoff_core_coordinate s A hA hLen C hconv o ho i k hk hSide x hx),?_⟩
  intro h
  have ha : (s : ℝ) * |(coordinates A hA x).1| < a := by
    apply lt_of_not_ge
    intro hle
    apply h
    rw [literal_positive_marked_areaOfDisplacement s A hA hLen x]
    exact (physical_end_cutoffs_left (neg_lt_neg hba) (neg_le_neg hle)).1
  refine ⟨hCoverage x hx ha,?_⟩
  have hDis := (actual_waist_scaled_transverse_displacement_bounds A hA x).2
  rw [hLen] at hDis
  linarith only [hDis,ha,hD]

/-- At the true marked cusp the retained distance readout is the
reciprocal height in the literal normalized marked endpoint frame. -/
theorem literal_endpoint_marked_cutoff_core_profile
    (a b d : ℝ) (hba : b < a) (hd : 0 < d) (ha : a ≤ 2 * Real.sinh d)
    (x : ℍ) :
    let A := (originalPinchedCuspPrimitive.val : SL(2, ℝ))
    let f := physicalEndExteriorCutoff (-a) (-b)
    let q := literalMarkedAreaOfDisplacement 0 (dist x (A • x))
    q = ((literalPinchingEndpointFrame⁻¹ • x).im)⁻¹ ∧
      (f (-q) ≠ 0 → x ∈ displacementRegion A d ∧ dist x (A • x) ≤ a) := by
  dsimp only
  let A := (originalPinchedCuspPrimitive.val : SL(2, ℝ))
  let D := dist x (A • x)
  let Q := literalPinchingEndpointFrame
  let q := literalMarkedAreaOfDisplacement 0 D
  have hFrame : inFrame Q A = unipotent (-1) ∨ inFrame Q A = -unipotent (-1) :=
    Or.inr original_marked_endpoint_frame_period
  have hQ : q = ((Q⁻¹ • x).im)⁻¹ :=
    literal_endpoint_marked_areaOfDisplacement Q A (-1) (by norm_num) hFrame x
  refine ⟨hQ,?_⟩
  intro hn
  have hqa : q < a := lt_of_not_ge (fun hh => hn
    (physical_end_cutoffs_left (neg_lt_neg hba) (neg_le_neg hh)).1)
  have hHeight := normalized_height_of_parabolic_displacement Q A (-1) (by norm_num) hFrame x
  rw [abs_neg,abs_one,div_one] at hHeight
  have hInv := congrArg Inv.inv hHeight
  rw [uniformHeight,one_div,inv_inv,← hQ] at hInv
  change 2 * Real.sinh (D / 2) = q at hInv
  have hSin : Real.sinh (D / 2) < Real.sinh d := by linarith only [hInv,hqa,ha]
  have hMove := Real.sinh_lt_sinh.mp hSin
  have hD : D / 2 ≤ Real.sinh (D / 2) :=
    Real.self_le_sinh_iff.mpr (div_nonneg dist_nonneg (by norm_num))
  exact ⟨by change D < 2*d; linarith only [hMove],by linarith only [hD,hInv,hqa]⟩

end WP.V5.Spectral.SchulzeExact
