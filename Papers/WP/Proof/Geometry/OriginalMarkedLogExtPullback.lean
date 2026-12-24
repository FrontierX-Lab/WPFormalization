import Papers.WP.Proof.Geometry.OriginalMarkedLogExtIsomorphism
import Papers.WP.Proof.Geometry.Node.ActualMarkedKernelGlobalBaseChange

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt
open WP.Geometry.OriginalExtAmbientTwist
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.LineFrame WP.Geometry.ModuleHomSheaf.Gluing
namespace WP.Geometry.OriginalMarkedLogExt.GeneratorNormalization
universe u

/-- The true Hom coefficient evaluates on the inverse-frame unit generator, for ANY target. -/
theorem coefficient_evaluation (X : Scheme.{u}) (A B : X.Modules) (U : X.Opens)
    (a : A.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U)
    {V : X.Opens} (h : V ≤ U) (φ : HomSection X A B V) :
    frameCoefficientEquiv X A B a h φ =
      WP.Geometry.ModuleHomSheaf.evaluation X A B V φ
        (a.inv.val.app (op (Over.mk (homOfLE h))) (1 : Γ(X, V))) := by
  rw [frameCoefficientEquiv_apply, unitSectionEquiv_apply]
  change φ.val.app (op (Over.mk (𝟙 V)))
      ((restrict X _ A h a.inv).val.app (op (Over.mk (𝟙 V))) (1 : Γ(X, V))) = _
  rw [restrict_app]
  change φ.val.app (op (Over.mk (𝟙 V)))
    (a.inv.val.app (op (Over.mk (𝟙 V ≫ homOfLE h))) (1 : Γ(X, V))) = _
  rw [Category.id_comp]
  rfl

/-- A whole frame square determines the actual value of the Hom on both generators. -/
theorem evaluation_generators (X : Scheme.{u}) (M A B : X.Modules) (U : X.Opens)
    (m : M.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U)
    (a : A.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U)
    (b : B.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U)
    (φ : M ⟶ homSheaf X A B)
    (hφ : φ.over U ≫ (overHomFrameIso X A B a).hom ≫ b.hom = m.hom)
    {V : X.Opens} (h : V ≤ U) :
    WP.Geometry.ModuleHomSheaf.evaluation X A B V
      (φ.app V (m.inv.val.app (op (Over.mk (homOfLE h))) (1 : Γ(X, V))))
      (a.inv.val.app (op (Over.mk (homOfLE h))) (1 : Γ(X, V))) =
      b.inv.val.app (op (Over.mk (homOfLE h))) (1 : Γ(X, V)) := by
  have he : m.inv ≫ φ.over U ≫ (overHomFrameIso X A B a).hom = b.inv := by
    apply (cancel_mono b.hom).mp
    calc
      _ = m.inv ≫ (φ.over U ≫ (overHomFrameIso X A B a).hom ≫ b.hom) := by
        simp only [Category.assoc]
      _ = m.inv ≫ m.hom := congrArg (fun t => m.inv ≫ t) hφ
      _ = 𝟙 _ := m.inv_hom_id
      _ = _ := b.inv_hom_id.symm
  have hv := congrArg (fun t : HomSection X (SheafOfModules.unit X.ringCatSheaf) B U =>
    t.val.app (op (Over.mk (homOfLE h))) (1 : Γ(X, V))) he
  change frameCoefficientEquiv X A B a h
    (φ.app V (m.inv.val.app (op (Over.mk (homOfLE h))) (1 : Γ(X, V)))) = _ at hv
  exact (coefficient_evaluation X A B U a h _).symm.trans hv

end WP.Geometry.OriginalMarkedLogExt.GeneratorNormalization

namespace WP.Geometry.OriginalMarkedLogExt
variable (K : Type) [Field K]

/-- The ideal generator is the original categorical-kernel lift, on every subopen. -/
theorem idealOverFrame_inv_app (i : Fin 3)
    (V : (ProjectiveMarkedSmoothing.Family K).Opens) (h : V ≤ familyChart K i)
    (r : Γ(ProjectiveMarkedSmoothing.Family K, V)) :
    (idealOverFrame K i).inv.val.app (op (Over.mk (homOfLE h))) r =
      r • markedRes K h (familyKernelGenerator K i) := by
  change (negativeTwistToMarkedKernel K).app V
    ((quadraticLocalFrame K i V h).symm r) = _
  rw [negativeTwistToMarkedKernel_local K V
    ((quadraticLocalFrame K i V h).symm r) i h, LinearEquiv.apply_symm_apply]

/-- Its inclusion is multiplication by the unchanged actual Q/X_i squared section. -/
theorem idealOverFrame_inv_inclusion (i : Fin 3)
    (V : (ProjectiveMarkedSmoothing.Family K).Opens) (h : V ≤ familyChart K i)
    (r : Γ(ProjectiveMarkedSmoothing.Family K, V)) :
    (markedIdealInclusion K).app V
      ((idealOverFrame K i).inv.val.app (op (Over.mk (homOfLE h))) r) =
      r * cartierRes K h (familyQuadraticSection K i) := by
  rw [idealOverFrame_inv_app, Scheme.Modules.Hom.app_smul, markedInclusion_res,
    familyKernelGenerator_inclusion]
  rfl

/-- The positive generator evaluates on the ACTUAL marked-ideal generator to original W's
native generator, with no sign or volume renormalization. -/
theorem positiveLogIso_generator_evaluation (i : Fin 3)
    (V : (ProjectiveMarkedSmoothing.Family K).Opens) (h : V ≤ familyChart K i) :
    WP.Geometry.ModuleHomSheaf.evaluation (ProjectiveMarkedSmoothing.Family K)
      (originalIdeal K) (extMatchingKernel K) V
      ((positiveLogIso K).hom.app V
        ((positiveOriginalOverFrame K i).inv.val.app (op (Over.mk (homOfLE h)))
          (1 : Γ(ProjectiveMarkedSmoothing.Family K, V))))
      (markedRes K h (familyKernelGenerator K i)) =
      (nativeKernelOverFrame K i).inv.val.app (op (Over.mk (homOfLE h)))
        (1 : Γ(ProjectiveMarkedSmoothing.Family K, V)) := by
  have he := GeneratorNormalization.evaluation_generators
    (ProjectiveMarkedSmoothing.Family K) (positiveLine K) (originalIdeal K)
    (extMatchingKernel K) (familyChart K i) (positiveOriginalOverFrame K i)
    (idealOverFrame K i) (nativeKernelOverFrame K i) (positiveLogIso K).hom
    (positiveLogIso_over_frame K i) h
  rw [idealOverFrame_inv_app, one_smul] at he
  exact he

/-- The unchanged original ideal has genuine unit frames; canonical Hom pullback is an iso. -/
theorem idealComparison_isIso {X : Scheme} (f : X ⟶ ProjectiveMarkedSmoothing.Family K)
    (N : (ProjectiveMarkedSmoothing.Family K).Modules) :
    IsIso (comparison f (originalIdeal K) N) :=
  comparison_isIso_of_unit_frames (ProjectiveMarkedSmoothing.Family K) (originalIdeal K) N f
    (familyChart K) (familyCharts_cover K) (idealOverFrame K)

variable (L : Type) [Field L] (ρ : Polynomial K →+* L)
    (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)

/-- Honest target of canonical base change: actual field marked kernel and pulled original W.
The previously proved stock-derived chart identifications are not re-proved here. -/
def pulledFieldLogExt : (MarkedKernelBaseChange.Fibre K L ρ).Modules :=
  homSheaf (MarkedKernelBaseChange.Fibre K L ρ)
    (MarkedKernelBaseChange.fieldModuleKernel K L ρ)
    ((Scheme.Modules.pullback (MarkedKernelBaseChange.actualFieldMap K L ρ hc)).obj
      (extMatchingKernel K))

/-- This target uses the SAME original actual fibre Ext line, not an independent model. -/
theorem pulledFieldLogExt_eq_actualNativeLine : pulledFieldLogExt K L ρ hc =
    homSheaf (MarkedKernelBaseChange.Fibre K L ρ)
      (MarkedKernelBaseChange.fieldModuleKernel K L ρ)
      (ConicNativeExt.actualFibreExtLine K L ρ hc) := rfl

/-- Canonical comparison followed by the PROVED original marked-kernel base-change iso. -/
def fieldLogComparisonIso :
    (Scheme.Modules.pullback (MarkedKernelBaseChange.actualFieldMap K L ρ hc)).obj
      (logExt K) ≅ pulledFieldLogExt K L ρ hc := by
  have := idealComparison_isIso K (MarkedKernelBaseChange.actualFieldMap K L ρ hc)
    (extMatchingKernel K)
  exact asIso (comparison (MarkedKernelBaseChange.actualFieldMap K L ρ hc)
      (originalIdeal K) (extMatchingKernel K)) ≪≫
    homIso (MarkedKernelBaseChange.Fibre K L ρ)
      (MarkedKernelBaseChange.actualMarkedKernelGlobalIso K L ρ hc) (Iso.refl _)

/-- The entire field arrow uses the original canonical comparison and original kernel map. -/
theorem fieldLogComparisonIso_hom : (fieldLogComparisonIso K L ρ hc).hom =
    comparison (MarkedKernelBaseChange.actualFieldMap K L ρ hc)
      (originalIdeal K) (extMatchingKernel K) ≫
    mapHom (MarkedKernelBaseChange.Fibre K L ρ)
      ((Scheme.Modules.pullback (MarkedKernelBaseChange.actualFieldMap K L ρ hc)).obj
        (originalIdeal K))
      ((Scheme.Modules.pullback (MarkedKernelBaseChange.actualFieldMap K L ρ hc)).obj
        (extMatchingKernel K))
      (MarkedKernelBaseChange.actualMarkedKernelGlobalIso K L ρ hc).inv (𝟙 _) := rfl

/-- The original positive line specializes to this genuine marked Hom, along the SAME rho. -/
def fieldPositiveLogIso :
    (Scheme.Modules.pullback (MarkedKernelBaseChange.actualFieldMap K L ρ hc)).obj
      (positiveLine K) ≅ pulledFieldLogExt K L ρ hc :=
  (Scheme.Modules.pullback (MarkedKernelBaseChange.actualFieldMap K L ρ hc)).mapIso
    (positiveLogIso K) ≪≫ fieldLogComparisonIso K L ρ hc

end WP.Geometry.OriginalMarkedLogExt
