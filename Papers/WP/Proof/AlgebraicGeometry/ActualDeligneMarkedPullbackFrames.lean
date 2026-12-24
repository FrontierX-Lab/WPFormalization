import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedPointIsoOverId

/-! Using induced frames on both legs gives precisely the geometric cotangent cocycle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence
variable {g n : ℕ} {B C S : Scheme.{0}}
    (F : StableMarkedCurveFamily B g n) (G : StableMarkedCurveFamily C g n)
    (p : S ⟶ B) (q : S ⟶ C) (i : Fin n)
    (r : unit B ≅ markedCotangent F i) (s : unit C ≅ markedCotangent G i)

def pulledFrame : unit S ≅ markedCotangent (cartesianStableFamily F p) i := by
  let _ := stableMarkedCotangent_baseChangeMap_isIso F p i
  exact framePullback p r ≪≫ asIso (stableMarkedCotangent_baseChangeMap F p i)

theorem pulledFrame_identity :
    letI := stableMarkedCotangent_baseChangeMap_isIso F p i
    unitIsoCoefficient (framePullback p r ≪≫ asIso (stableMarkedCotangent_baseChangeMap F p i)
      ≪≫ (pulledFrame F p i r).symm) = 1 := by
  rw [← Iso.trans_assoc]
  change unitIsoCoefficient (pulledFrame F p i r ≪≫ (pulledFrame F p i r).symm) = 1
  rw [Iso.self_symm_id]
  rfl

theorem pulledFrame_span (e : cartesianStableFamily F p ⟶ cartesianStableFamily G q) :
    unitIsoCoefficient (pulledFrame F p i r ≪≫ stableMarkedCotangent_iso e i ≪≫
      (pulledFrame G q i s).symm) = markedCotangentTransition e i r s := by
  let _ := stableMarkedCotangent_baseChangeMap_isIso F p i
  let _ := stableMarkedCotangent_baseChangeMap_isIso G q i
  let a := asIso (stableMarkedCotangent_baseChangeMap F p i)
  let b := asIso (stableMarkedCotangent_baseChangeMap G q i)
  change unitIsoCoefficient ((framePullback p r ≪≫ a) ≪≫ stableMarkedCotangent_iso e i ≪≫
    (b.symm ≪≫ (framePullback q s).symm)) =
      unitIsoCoefficient (framePullback p r ≪≫ (a ≪≫ stableMarkedCotangent_iso e i ≪≫ b.symm)
        ≪≫ (framePullback q s).symm)
  simp only [Iso.trans_assoc]

end WP.AlgebraicGeometry.MarkedCurves.Deligne
