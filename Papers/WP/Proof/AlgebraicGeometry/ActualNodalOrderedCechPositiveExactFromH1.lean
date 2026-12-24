import Papers.WP.Proof.AlgebraicGeometry.ActualNodalAffineSubopen
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineUnionOrderedCechH1

/-! Actual finite affine ordered Čech complexes on an original
geometric nodal curve have only their native H¹ obstruction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsNoetherian X] [X.IsSeparated] [IsReduced X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (L : X.Modules) [L.IsQuasicoherent]

private abbrev M := (affineGroundModuleSheafFunctor q).obj L

include hNodal hDim e in
/-- All positive ordered Čech degrees of an actual finite affine
cover of the original nodal curve are exact if its native H¹ is zero. -/
theorem actualNodal_orderedCech_positiveExact_of_nativeH1_zero
    {m : ℕ} (U : Fin m → X.Opens) (hU : iSup U = ⊤)
    (hAff : ∀ i, IsAffineOpen (U i))
    (hH1 : Subsingleton (actualNativeAffineModuleCohomology q L 1)) :
    actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex (M q L) U) := by
  intro j
  cases j with
  | zero =>
    let _ := structureHasExt X
    exact actualFiniteOrderedCech_exact_one_of_nativeH1_zero (M q L) U hU hH1
  | succ j =>
    apply actualFiniteOrderedCechComplex_exact_above_one_of_local_exactOne (M q L)
      IsAffineOpen _ m U hAff j
    intro W hW r V hV
    apply actualFiniteOrderedCech_exact_one_of_affine_union q L V
    exact actualNodal_subopen_of_affine_isAffine q hNodal hDim e hW (iSup_le hV)

end WP.AlgebraicGeometry.MarkedCurves
