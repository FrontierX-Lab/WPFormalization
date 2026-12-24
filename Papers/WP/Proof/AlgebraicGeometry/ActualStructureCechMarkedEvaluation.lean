import Papers.WP.Proof.AlgebraicGeometry.ActualStructureAugmentedOrderedCech
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Evaluating actual degree-zero cochains at a section over a local base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))
  (s : Spec (CommRingCat.of R) ⟶ X) (hs : s ≫ q = 𝟙 _)
  {l : ℕ} (U : Fin l → X.Opens)

private abbrev F := (affineGroundModuleSheafFunctor q).obj (SheafOfModules.unit X.ringCatSheaf)
private abbrev C := actualFiniteOrderedCechComplex (F q) U
private abbrev singleton (i : Fin l) : {w : Fin 1 → Fin l // StrictMono w} :=
  ⟨fun _ => i, fun _ _ h => (h.ne (Subsingleton.elim _ _)).elim⟩
private abbrev W (i : Fin l) := ⨅ j, U ((singleton i).val j)

private theorem markedEval_restrict (V : X.Opens) (h : ⊤ ≤ s ⁻¹ᵁ V) :
    X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op ≫
      s.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom = evaluation s := by
  rw [Scheme.Hom.map_appLE_assoc]
  exact congrArg (· ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) s.appLE_eq_app

set_option maxHeartbeats 1050000 in
-- Use the actual restriction map, followed by the given section, for the ground-linear action.
/-- Evaluation of a degree-zero cochain at a section in the selected chart. -/
def actualStructureCechMarkedEvaluation (i : Fin l) (h : ⊤ ≤ s ⁻¹ᵁ W U i) :
    (C q U).X 0 →ₗ[R] R := by
  let a := s.appLE (W U i) ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom
  have hconst : ∀ r : R, a (CurveGenus.affineGroundConstants q (W U i) r) = r := by
    intro r
    have ht : CurveGenus.affineGroundConstants q ⊤ = constants q :=
      congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ w) q.appLE_eq_app
    have hw := CurveGenus.affineGroundConstants_restrict q (show W U i ≤ ⊤ from le_top)
    rw [ht] at hw
    have H : CurveGenus.affineGroundConstants q (W U i) ≫ a = 𝟙 _ := by
      rw [← hw, Category.assoc]
      exact (congrArg (constants q ≫ ·) (markedEval_restrict s (W U i) h)).trans
        (constants_evaluation q s hs)
    exact ConcreteCategory.congr_hom H r
  refine { toFun := fun z => a (z (singleton i)), map_add' := ?_, map_smul' := ?_ }
  · intro z z'
    exact map_add a.hom _ _
  · intro r z
    let x : (F q).obj.obj (op (W U i)) := z (singleton i)
    change a (r • x) = r * a x
    rw [affineGroundModuleSheafFunctor_smul]
    change a (CurveGenus.affineGroundConstants q (W U i) r * (show Γ(X, W U i) from x)) = _
    rw [map_mul, hconst]

/-- On a genuine global section the cochain evaluation is its original marked value. -/
theorem actualStructureCechMarkedEvaluation_top (i : Fin l) (h : ⊤ ≤ s ⁻¹ᵁ W U i)
    (x : (F q).obj.obj (op ⊤)) :
    actualStructureCechMarkedEvaluation q s hs U i h
      (actualFiniteOrderedCech_topCochain (F q) U x) = evaluation s x := by
  exact ConcreteCategory.congr_hom (markedEval_restrict s (W U i) h) x

include hs in
/-- Over a local ring the chart containing the closed value contains the whole
section. The resulting cochain functional splits the actual constant augmentation. -/
theorem exists_actualStructureCechMarkedEvaluation [IsLocalRing R] (hCover : iSup U = ⊤) :
    ∃ e : (C q U).X 0 →ₗ[R] R,
      (∀ x, e (actualFiniteOrderedCech_topCochain (F q) U x) = evaluation s x) ∧
      ∀ r, e (actualStructureOrderedCechAugmentation q U r) = r := by
  have h : s (IsLocalRing.closedPoint R) ∈ iSup U := by rw [hCover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
  have hw : W U i = U i := le_antisymm (iInf_le _ 0) (le_iInf fun _ => le_rfl)
  have hImage : ⊤ ≤ s ⁻¹ᵁ W U i := by
    rw [hw]
    intro x _
    exact (IsLocalRing.specializes_closedPoint x).mem_open (s ⁻¹ᵁ U i).isOpen hi
  refine ⟨actualStructureCechMarkedEvaluation q s hs U i hImage,
    actualStructureCechMarkedEvaluation_top q s hs U i hImage, fun r => ?_⟩
  rw [actualStructureOrderedCechAugmentation, LinearMap.comp_apply,
    actualStructureCechMarkedEvaluation_top]
  exact ConcreteCategory.congr_hom (constants_evaluation q s hs) r

end WP.AlgebraicGeometry.MarkedCurves
