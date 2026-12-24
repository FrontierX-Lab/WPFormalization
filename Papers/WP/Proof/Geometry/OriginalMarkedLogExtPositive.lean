import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt
open WP.Geometry.OriginalExtAmbientTwist
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.LineFrame WP.Geometry.ModuleHomSheaf.Gluing
namespace WP.Geometry.OriginalMarkedLogExt.FrameUnits
universe u
/-- Inverting actual frame isomorphisms gives the reciprocal unit coefficient relation. -/
theorem hom_change_of_inv_change (Z : Scheme.{u}) (A B : Z.Modules) (U : Z.Opens)
    (a b : A.over U ≅ B.over U) (r : Γ(Z, U)ˣ) (h : b.inv = r.val • a.inv) :
    b.hom = (r⁻¹).val • a.hom := by
  apply (cancel_epi b.inv).mp
  calc
    _ = 𝟙 _ := b.inv_hom_id
    _ = (r⁻¹).val • (r.val • (𝟙 (B.over U))) := by
      have hr : (r⁻¹).val * r.val = 1 := r.inv_val
      exact ((smul_smul (r⁻¹).val r.val (𝟙 (B.over U))).trans
        ((congrArg (fun t : Γ(Z, U) => t • (𝟙 (B.over U))) hr).trans
          (one_smul (Γ(Z, U)) (𝟙 (B.over U))))).symm
    _ = b.inv ≫ ((r⁻¹).val • a.hom) := by
      rw [FrameTransport.comp_smul, h, FrameTransport.smul_comp, a.inv_hom_id]

end WP.Geometry.OriginalMarkedLogExt.FrameUnits

namespace WP.Geometry.OriginalMarkedLogExt
variable (K : Type) [Field K]

/-- The unchanged original four-mark ideal is the actual categorical kernel of evaluation. -/
abbrev originalIdeal := markedIdealSheaf K

/-- Actual O-linear Cartier-dual Ext line; no omega or dualizing property is assigned to it. -/
def logExt : (ProjectiveMarkedSmoothing.Family K).Modules :=
  homSheaf (ProjectiveMarkedSmoothing.Family K) (originalIdeal K) (extMatchingKernel K)

/-- Original marked-ideal frames, produced by the PROVED actual quadratic-ideal isomorphism. -/
def idealOverFrame (i : Fin 3) : (originalIdeal K).over (familyChart K i) ≅
    (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf).over
      (familyChart K i) :=
  (SheafOfModules.overFunctor (ProjectiveMarkedSmoothing.Family K).ringCatSheaf
    (familyChart K i)).mapIso (markedIdealNegativeQuadraticIso K) ≪≫ quadraticLocalSheafIso K i

/-- The actual quadratic matching sheaf is the original generic matching construction. -/
theorem quadraticModel_eq : negativeQuadraticTwist K =
    ThreeChartLineSheaf.lineSheaf (ProjectiveMarkedSmoothing.Family K)
      (familyChart K) (quadraticOverlapUnit K) := rfl

/-- The original ratio identities supply the actual squared-unit cocycle. -/
theorem quadraticCocycle : ThreeChartLineSheaf.Cocycle (ProjectiveMarkedSmoothing.Family K)
    (familyChart K) (quadraticOverlapUnit K) := by
  intro U i j k hi hj hk
  exact quadraticRestrictedUnit_cocycle K U i j k hi hj hk

/-- Original quadratic frames, with their original squared ratio, as whole arrows. -/
theorem quadraticFrame_hom_change (i j : Fin 3) :
    (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (negativeQuadraticTwist K)
      (quadraticLocalSheafIso K j) (familyOverlap_le_right K i j)).hom =
    (quadraticOverlapUnit K i j).val •
      (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (negativeQuadraticTwist K)
        (quadraticLocalSheafIso K i) (familyOverlap_le_left K i j)).hom := by
  have h := ThreeChartFrames.frameOn_hom_change (ProjectiveMarkedSmoothing.Family K)
    (familyChart K) (quadraticOverlapUnit K) (quadraticCocycle K)
    (familyOverlap K i j) i j (familyOverlap_le_left K i j) (familyOverlap_le_right K i j)
  have hr : ThreeChartLineSheaf.multiplier (ProjectiveMarkedSmoothing.Family K)
      (familyChart K) (quadraticOverlapUnit K) (familyOverlap K i j) i j
      (familyOverlap_le_left K i j) (familyOverlap_le_right K i j) =
      (quadraticOverlapUnit K i j).val := by
    change (ProjectiveMarkedSmoothing.Family K).presheaf.map (𝟙 _) _ = _
    simp
  rw [hr] at h
  exact h

/-- The actual original four-mark ideal has the same whole squared-ratio coefficients. -/
theorem idealOverFrame_hom_change (i j : Fin 3) :
    (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (originalIdeal K)
      (idealOverFrame K j) (familyOverlap_le_right K i j)).hom =
    (quadraticOverlapUnit K i j).val •
      (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (originalIdeal K)
        (idealOverFrame K i) (familyOverlap_le_left K i j)).hom :=
  FrameTransport.transport_hom_change (ProjectiveMarkedSmoothing.Family K)
    (negativeQuadraticTwist K) (originalIdeal K) (markedIdealNegativeQuadraticIso K).symm
    (familyOverlap_le_left K i j) (familyOverlap_le_right K i j)
    (quadraticLocalSheafIso K i) (quadraticLocalSheafIso K j)
    (quadraticOverlapUnit K i j).val (quadraticFrame_hom_change K i j)

end WP.Geometry.OriginalMarkedLogExt

