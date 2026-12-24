import Papers.WP.Proof.Geometry.ActualFourMarkedCanonicalNativeRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFrameOverlapDifferentialReadout

/-! The original canonical module uses the same native transition as the
original Ext line on both overlaps with the Z chart. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential
open WP.AlgebraicGeometry.MarkedCurves WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole WP.Geometry.ProjectiveNodeComponents

namespace WP.Geometry.GlobalConormal

open ProjectiveMarkedSmoothing
open private framePoint infinityPoint nodePoint
  from Papers.WP.Proof.Geometry.ActualFourMarkedCanonicalFiniteNativeAtlas

variable (K : Type) [Field K]

private abbrev F (i : Fin 3) := actualFourMarkedCanonicalFiniteNativeFrames K i
private abbrev A := markedBaseRing K
private abbrev W (b : Bool) := familyOverlap K (activeIndex b) 2
private abbrev u (b : Bool) := familyOverlapUnit K (activeIndex b) 2
private abbrev s (b : Bool) : ℤ := if b then -1 else 1

private theorem leftChart (b : Bool) : W K b ≤ (F K (activeIndex b)).originalOpen := by
  rw [actualFourMarkedCanonicalFiniteNativeFrames_open]
  change familyOverlap K (activeIndex b) 2 ≤ familyChart K (activeIndex b)
  rw [familyOverlap_eq]
  exact inf_le_left

private theorem rightChart (b : Bool) : W K b ≤ (F K 2).originalOpen := by
  rw [actualFourMarkedCanonicalFiniteNativeFrames_open]
  change familyOverlap K (activeIndex b) 2 ≤ familyChart K 2
  rw [familyOverlap_eq]
  exact inf_le_right

private theorem overlapAffine (b : Bool) [((Family K) : Scheme).IsSeparated] :
    IsAffineOpen (W K b) := by
  rw [W, familyOverlap_eq]
  exact ((actualFourMarkedCanonicalFiniteNativeFrames_open K (activeIndex b)) ▸
    (F K (activeIndex b)).originalOpen_isAffine).inf
    ((actualFourMarkedCanonicalFiniteNativeFrames_open K 2) ▸ (F K 2).originalOpen_isAffine)

private def nativeCoordinate (i j : Fin 3) : (F K i).ring :=
  (actualFourMarkedCanonicalNativeRingIso K i).hom (nativeRatioValues K i j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
-- Unfold the actual finite frame and coordinate ring isomorphism in each polynomial chart.
private theorem originalInfinityDifferential (b : Bool) :
    let E := F K (activeIndex b)
    letI := E.ground
    E.frame.symm (E.line.fundamental (D (A K) E.ring (nativeCoordinate K (activeIndex b) 2))) =
      s b := by
  cases b
  · change _ = ((1 : ℤ) : (F K 0).ring)
    rw [Int.cast_one]
    exact actualFourMarkedInfinityCanonicalOrientedFrame_D_X K false
      (framePoint K 0) ⟨infinityPoint K, rfl⟩
  · change _ = ((-1 : ℤ) : (F K 1).ring)
    rw [Int.cast_neg, Int.cast_one]
    exact actualFourMarkedInfinityCanonicalOrientedFrame_D_X K true
      (framePoint K 1) ⟨infinityPoint K, rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
-- Identify each finite native Z-chart coordinate with its ordered nodal differential.
private theorem originalNodeDifferential (b : Bool) :
    let E := F K 2
    letI := E.ground
    E.frame.symm (E.line.fundamental (D (A K) E.ring (nativeCoordinate K 2 (activeIndex b)))) =
      -(s b : E.ring) * nativeCoordinate K 2 (activeIndex b) := by
  cases b
  · change _ = -((1 : ℤ) : (F K 2).ring) * nativeCoordinate K 2 0
    rw [Int.cast_one, neg_one_mul]
    have h := actualFourMarkedNodeCanonicalOrientedFrame_D K 0
      (framePoint K 2) ⟨nodePoint K, rfl⟩
    change _ = -(zCoordinate K 0) at h
    exact h
  · change _ = -((-1 : ℤ) : (F K 2).ring) * nativeCoordinate K 2 1
    rw [Int.cast_neg, Int.cast_one, neg_neg, one_mul]
    have h := actualFourMarkedNodeCanonicalOrientedFrame_D K 1
      (framePoint K 2) ⟨nodePoint K, rfl⟩
    change _ = -(-zCoordinate K 1) at h
    rw [neg_neg] at h
    exact h

private theorem originalInfinityCoordinate (b : Bool) (hW : IsAffineOpen (W K b)) :
    letI := actualAffineMapAlgebra ((F K (activeIndex b)).fromAffineOpen hW (leftChart K b))
    algebraMap (F K (activeIndex b)).ring Γ(Family K, W K b)
      (nativeCoordinate K (activeIndex b) 2) = (u K b).val :=
  (actualFourMarkedCanonicalNativeRestriction K (activeIndex b) hW (leftChart K b)
    (nativeRatioValues K (activeIndex b) 2)).trans <|
    nativeRingToOverlapSections_ratio K (activeIndex b) 2

private theorem originalNodeCoordinate (b : Bool) (hW : IsAffineOpen (W K b)) :
    letI := actualAffineMapAlgebra ((F K 2).fromAffineOpen hW (rightChart K b))
    algebraMap (F K 2).ring Γ(Family K, W K b)
      (nativeCoordinate K 2 (activeIndex b)) = ((u K b)⁻¹).val := by
  let := actualAffineMapAlgebra ((F K 2).fromAffineOpen hW (rightChart K b))
  obtain h := actualFourMarkedCanonicalNativeRestriction K 2 hW (rightChart K b)
    (nativeRatioValues K 2 (activeIndex b))
  refine h.trans ?_
  rw [chartRingToOpen_ratio]
  exact nativeFrameCoefficient_overlap_inverse K (activeIndex b) 2

private theorem infinityOnOverlap (b : Bool) (hW : IsAffineOpen (W K b)) :
    (F K (activeIndex b)).overlapDifferentialCoefficient hW (leftChart K b) (u K b).val =
      (s b : Γ(Family K, W K b)) := by
  let := actualAffineMapAlgebra ((F K (activeIndex b)).fromAffineOpen hW (leftChart K b))
  rw [← originalInfinityCoordinate K b hW,
    ActualRelativeCanonicalModuleFrame.overlapDifferentialCoefficient_algebraMap,
    originalInfinityDifferential, map_intCast]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
-- Normalize the reciprocal differential in the actual localized module and coefficient ring.
private theorem nodeOnOverlap (b : Bool) (hW : IsAffineOpen (W K b)) :
    (F K 2).overlapDifferentialCoefficient hW (rightChart K b) (u K b).val =
      (u K b).val * (s b : Γ(Family K, W K b)) := by
  let := actualAffineMapAlgebra ((F K 2).fromAffineOpen hW (rightChart K b))
  have h := (F K 2).overlapDifferentialCoefficient_inv hW (rightChart K b) (u K b)⁻¹
  rw [inv_inv, ← originalNodeCoordinate K b hW,
    ActualRelativeCanonicalModuleFrame.overlapDifferentialCoefficient_algebraMap,
    originalNodeDifferential, map_mul, map_neg, map_intCast, originalNodeCoordinate] at h
  refine h.trans ?_
  have hu : (u K b).val * ((u K b)⁻¹).val = 1 := (u K b).mul_inv
  calc
    -(u K b).val ^ 2 * (-(s b : Γ(Family K, W K b)) * ((u K b)⁻¹).val) =
        ((u K b).val * (s b : Γ(Family K, W K b))) *
          ((u K b).val * ((u K b)⁻¹).val) := by ring
    _ = _ := by rw [hu, mul_one]

/-- On the actual X–Z and Y–Z overlaps, the original canonical
coefficient comparison uses the actual ratio `Z/X` or `Z/Y`. -/
theorem actualFourMarkedCanonicalInfinityNodeTransition [((Family K) : Scheme).IsSeparated]
    (b : Bool) : (F K (activeIndex b)).transition (F K 2) (overlapAffine K b)
      (leftChart K b) (rightChart K b) = u K b := by
  apply ActualRelativeCanonicalModuleFrame.transition_eq_of_overlapDifferentialCoefficient
    (a := (u K b).val)
  · rw [infinityOnOverlap]
    cases b
    · simp [s]
    · simp [s]
  · rw [infinityOnOverlap, nodeOnOverlap]

/-- The same transition restricts to every genuine affine subopen of
the original overlap and gives the same homogeneous ratio there. -/
theorem actualFourMarkedCanonicalInfinityNodeTransition_restrict
    [((Family K) : Scheme).IsSeparated] (b : Bool) {V : (Family K).Opens}
    (hV : IsAffineOpen V) (h : V ≤ W K b) :
    (((F K (activeIndex b)).transition (F K 2) hV
      (h.trans (leftChart K b)) (h.trans (rightChart K b))) : Γ(Family K, V)) =
      familyRatioOn K V (activeIndex b) 2 (fun _ hv => (h hv).1) := by
  have e := (F K (activeIndex b)).transition_restrict (F K 2) (overlapAffine K b) hV
    (leftChart K b) (rightChart K b) h
  rw [actualFourMarkedCanonicalInfinityNodeTransition K b] at e
  exact e.symm.trans (nativeRatio_overlap K (activeIndex b) 2 V h)

end WP.Geometry.GlobalConormal
