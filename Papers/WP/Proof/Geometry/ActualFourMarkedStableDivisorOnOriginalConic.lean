import Papers.WP.Proof.Geometry.ActualFourMarkedLocalStableCanonicalLine
import Papers.WP.Proof.AlgebraicGeometry.ActualDisjointClosedMarkingIdeals

/-! The stable marking divisor on the original four-marked family chart
has the same ideal as its original four ordered conic sections. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.GlobalFourMarked WP.Geometry.GlobalStability WP.Geometry.ThreePatchBase
open WP.Geometry.SmoothParameterChanges WP.Geometry.OriginalMarkedCartier

namespace WP.Geometry.GlobalConormal

open ProjectiveMarkedSmoothing

variable (K : Type) [Field K]

private abbrev changedStable (i : Fin 3) := changedFourMarkedStableFamily K (localBase K i)

/-- Each genuine stable marking pulls back to the same original labelled
section on the original conic and its original affine parameter. -/
theorem actualFourMarkedStableMarkOnOriginalConic (i : Fin 3) (j : Fin 4) :
    ((changedStable K i).prestable.marks j).ker.comap
        (actualFourMarkedCanonicalLocalIso K i).hom = (mark K (labelPermutation i j)).ker := by
  let σ := (changedStable K i).prestable.marks j
  let e := actualFourMarkedCanonicalLocalIso K i
  let b := markedBaseIso K
  have hmark : mark K (labelPermutation i j) ≫ e.hom = b.hom ≫ σ := by
    change mark K (labelPermutation i j) ≫ (actualFourMarkedCanonicalLocalIso K i).hom =
      (markedBaseIso K).hom ≫ changedMark K (localBase K i) j
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      congrArg (fun τ => (markedBaseIso K).hom ≫ τ)
        (actualFourMarkedCanonicalLocalIso_mark K i j)
  let h : IsPullback (mark K (labelPermutation i j)) b.hom e.hom σ :=
    IsPullback.of_vert_isIso ⟨hmark⟩
  let : IsClosedImmersion σ := stableMarked_section_isClosedImmersion (changedStable K i) j
  rw [← h.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

/-- The actual stable marked Cartier divisor is the original common
vanishing ideal of the conic's four sections. -/
theorem actualFourMarkedStableDivisorOnOriginalConic (i : Fin 3) :
    (actualStableMarkingDivisorIdeal (changedStable K i)).comap
      (actualFourMarkedCanonicalLocalIso K i).hom = markedIdealData K := by
  rw [actualStableMarkingDivisorIdeal_eq_iInf, idealData_comap_iInf_open]
  simp_rw [actualFourMarkedStableMarkOnOriginalConic]
  exact (labelPermutation i).surjective.iInf_comp (fun j => (mark K j).ker)

end WP.Geometry.GlobalConormal
