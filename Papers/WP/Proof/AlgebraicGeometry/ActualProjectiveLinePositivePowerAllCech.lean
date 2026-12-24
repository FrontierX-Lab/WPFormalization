import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLinePositivePowerLine
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechLastVertex
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineUnionOrderedCechH1
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineAffineOpens

/-! Positive exactness of the original ordered complexes for all finite families of opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.ProjectiveH1

variable (K : Type) [Field K]

private abbrev X := projectiveLine K

private abbrev M (d : ℕ) := actualProjectiveLinePositivePower K d
private abbrev A (d : ℕ) :=
  (affineGroundModuleSheafFunctor (lineStructureMorphism K)).obj (M K d)

private theorem quasiCoherent_of_line {Y : Scheme.{0}} {N : Y.Modules}
    (h : N.IsLocallyFree) : N.IsQuasicoherent := by
  let := h
  infer_instance

set_option maxHeartbeats 700000 in
-- The finite ordered complex keeps the original projective-line section types.
/-- Every positive degree of the actual finite ordered Čech complex of the
standard nonnegative power line is exact on every finite family of opens. -/
theorem actualProjectiveLinePositivePower_orderedCech_allPositiveExact (d : ℕ)
    {m : ℕ} (U : Fin m → (X K).Opens) :
    actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex (A K d) U) := by
  refine actualFiniteOrderedCechComplex_exact_of_exactOneOnIntersections (A K d)
    (fun _ => True) (fun _ _ _ _ => trivial) ?_ m U (fun _ => trivial)
  intro l T _
  by_cases hT : iSup T = ⊤
  · let := structureHasExt (X K)
    exact actualFiniteOrderedCech_exact_one_of_nativeH1_zero (A K d) T hT
      (actualProjectiveLinePositivePower_native_H1_subsingleton K d)
  · have hQ : (M K d).IsQuasicoherent :=
      quasiCoherent_of_line (actualProjectiveLinePositivePower_locallyFree K d)
    exact @actualFiniteOrderedCech_exact_one_of_affine_union K _ (X K)
      (lineStructureMorphism K) (M K d) hQ l T
      (actualProjectiveLine_properOpen_isAffineOpen K (iSup T) hT)

end WP.AlgebraicGeometry.ProjectiveH1
