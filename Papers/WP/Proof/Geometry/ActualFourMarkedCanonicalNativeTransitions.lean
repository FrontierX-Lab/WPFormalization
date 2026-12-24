import Papers.WP.Proof.Geometry.ActualFourMarkedCanonicalInfinityNodeTransition
import Papers.WP.Proof.Geometry.ActualFourMarkedCanonicalOverlapCover

/-! All genuine original canonical transitions are the original
hypersurface Ext transitions on the same conic. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry
open WP.AlgebraicGeometry.MarkedCurves WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole WP.Geometry.ProjectiveNodeComponents

namespace WP.Geometry.GlobalConormal

open ProjectiveMarkedSmoothing

variable (K : Type) [Field K] [(Family K).IsSeparated]

private abbrev F (i : Fin 3) := actualFourMarkedCanonicalFiniteNativeFrames K i

variable {W : (Family K).Opens} (hW : IsAffineOpen W)

private abbrev hFrame {i : Fin 3} (hi : W ≤ familyChart K i) : W ≤ (F K i).originalOpen :=
  hi.trans (actualFourMarkedCanonicalFiniteNativeFrames_open K i).ge

private abbrev tr (i j : Fin 3) (hi : W ≤ familyChart K i) (hj : W ≤ familyChart K j) :
    Γ(Family K, W)ˣ := (F K i).transition (F K j) hW (hFrame K hi) (hFrame K hj)

omit [(Family K).IsSeparated] in
private theorem sameChart (i : Fin 3) (hi : W ≤ familyChart K i) :
    (tr K hW i i hi hi).val = familyRatioOn K W i i hi := by
  rw [nativeRatio_self]
  exact congrArg Units.val ((F K i).transition_refl hW (hFrame K hi))

private theorem infinityNode (b : Bool) (hi : W ≤ familyChart K (activeIndex b))
    (hz : W ≤ familyChart K 2) :
    (tr K hW (activeIndex b) 2 hi hz).val = familyRatioOn K W (activeIndex b) 2 hi :=
  actualFourMarkedCanonicalInfinityNodeTransition_restrict K b hW (le_inf hi hz)

private theorem nodeInfinity (b : Bool) (hi : W ≤ familyChart K (activeIndex b))
    (hz : W ≤ familyChart K 2) :
    (tr K hW 2 (activeIndex b) hz hi).val = familyRatioOn K W 2 (activeIndex b) hz := by
  have h₀ : familyRatioOn K W 2 (activeIndex b) hz *
      familyRatioOn K W (activeIndex b) 2 hi = 1 := by
    rw [familyRatioOn_cocycle, nativeRatio_self]
  have h₁ : (tr K hW 2 (activeIndex b) hz hi).val *
      familyRatioOn K W (activeIndex b) 2 hi = 1 := by
    rw [← infinityNode K hW b hi hz]
    change (tr K hW 2 (activeIndex b) hz hi * tr K hW (activeIndex b) 2 hi hz).val = 1
    simp only [ActualRelativeCanonicalModuleFrame.transition_trans,
      ActualRelativeCanonicalModuleFrame.transition_refl, Units.val_one]
  have hu : IsUnit (familyRatioOn K W (activeIndex b) 2 hi) :=
    (infinityNode K hW b hi hz) ▸ (tr K hW (activeIndex b) 2 hi hz).isUnit
  exact hu.mul_right_cancel (h₁.trans h₀.symm)

private theorem viaNode (b c : Bool) (hi : W ≤ familyChart K (activeIndex b))
    (hj : W ≤ familyChart K (activeIndex c)) (hz : W ≤ familyChart K 2) :
    (tr K hW (activeIndex b) (activeIndex c) hi hj).val =
      familyRatioOn K W (activeIndex b) (activeIndex c) hi := by
  have h := (F K (activeIndex b)).transition_trans (F K 2) (F K (activeIndex c)) hW
    (hFrame K hi) (hFrame K hz) (hFrame K hj)
  calc
    _ = (tr K hW (activeIndex b) 2 hi hz).val * (tr K hW 2 (activeIndex c) hz hj).val :=
      congrArg Units.val h.symm
    _ = _ := by rw [infinityNode, nodeInfinity, familyRatioOn_cocycle]

/-- The genuine canonical coefficient comparison is the original
homogeneous ratio for every pair of original native charts. -/
theorem actualFourMarkedCanonicalNativeTransition (i j : Fin 3)
    (hi : W ≤ familyChart K i) (hj : W ≤ familyChart K j) :
    (tr K hW i j hi hj).val = familyRatioOn K W i j hi := by
  fin_cases i <;> fin_cases j
  · exact sameChart K hW 0 hi
  · exact viaNode K hW false true hi hj
      ((le_inf hi hj).trans (actualFourMarkedInfinityOverlap_le_nodeChart K))
  · exact infinityNode K hW false hi hj
  · exact viaNode K hW true false hi hj
      ((le_inf hj hi).trans (actualFourMarkedInfinityOverlap_le_nodeChart K))
  · exact sameChart K hW 1 hi
  · exact infinityNode K hW true hi hj
  · exact nodeInfinity K hW false hj hi
  · exact nodeInfinity K hW true hj hi
  · exact sameChart K hW 2 hi

end WP.Geometry.GlobalConormal
