import Papers.WP.Proof.Geometry.OriginalMarkedLogExtPositive

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt
open WP.Geometry.OriginalExtAmbientTwist
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.LineFrame WP.Geometry.ModuleHomSheaf.Gluing
namespace WP.Geometry.OriginalMarkedLogExt
variable (K : Type) [Field K]

/-- The inverse ideal frame has the reciprocal of the original squared unit. -/
theorem idealOverFrame_inv_change (i j : Fin 3) :
    (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (originalIdeal K)
      (idealOverFrame K j) (familyOverlap_le_right K i j)).inv =
    ((quadraticOverlapUnit K i j)⁻¹).val •
      (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (originalIdeal K)
        (idealOverFrame K i) (familyOverlap_le_left K i j)).inv :=
  FrameUnits.hom_change_of_inv_change (ProjectiveMarkedSmoothing.Family K)
    (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf) (originalIdeal K)
    (familyOverlap K i j)
    (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (originalIdeal K)
      (idealOverFrame K i) (familyOverlap_le_left K i j)).symm
    (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (originalIdeal K)
      (idealOverFrame K j) (familyOverlap_le_right K i j)).symm
    (quadraticOverlapUnit K i j) (idealOverFrame_hom_change K i j)

/-- The true original positive coefficient frames have the reciprocal ratio. -/
theorem positiveOverFrame_hom_change (i j : Fin 3) :
    (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
      (positiveOriginalOverFrame K j) (familyOverlap_le_right K i j)).hom =
    ((familyOverlapUnit K i j)⁻¹).val •
      (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
        (positiveOriginalOverFrame K i) (familyOverlap_le_left K i j)).hom :=
  FrameUnits.hom_change_of_inv_change (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
    (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf)
    (familyOverlap K i j)
    (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
      (positiveOriginalOverFrame K i) (familyOverlap_le_left K i j))
    (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
      (positiveOriginalOverFrame K j) (familyOverlap_le_right K i j))
    (familyOverlapUnit K i j) (positiveOriginalOverFrame_inv_change K i j)

/-- The Hom frame uses the actual ideal and the original native Ext frame. -/
def logOverFrame (i : Fin 3) :
    (logExt K).over (familyChart K i) ≅
      (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf).over
        (familyChart K i) :=
  overHomFrameIso (ProjectiveMarkedSmoothing.Family K) (originalIdeal K)
    (extMatchingKernel K) (idealOverFrame K i) ≪≫ nativeKernelOverFrame K i

/-- The actual O-linear Hom frames have the same reciprocal ratio as original P. -/
theorem logOverFrame_hom_change (i j : Fin 3) :
    (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (logExt K)
      (logOverFrame K j) (familyOverlap_le_right K i j)).hom =
    ((familyOverlapUnit K i j)⁻¹).val •
      (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (logExt K)
        (logOverFrame K i) (familyOverlap_le_left K i j)).hom := by
  let C := ProjectiveMarkedSmoothing.Family K
  let I : C.Modules := originalIdeal K
  let W : C.Modules := extMatchingKernel K
  let T : C.Modules := SheafOfModules.unit C.ringCatSheaf
  let H : C.Modules := homSheaf C I W
  let V := familyOverlap K i j
  let hi := familyOverlap_le_left K i j
  let hj := familyOverlap_le_right K i j
  let r := familyOverlapUnit K i j
  let s := ((quadraticOverlapUnit K i j)⁻¹).val
  let ai : HomSection C H W V := restrict C H W hi
    (overHomFrameIso C I W (idealOverFrame K i)).hom
  let aj : HomSection C H W V := restrict C H W hj
    (overHomFrameIso C I W (idealOverFrame K j)).hom
  let bi : HomSection C W T V := restrict C W T hi (nativeKernelOverFrame K i).hom
  let bj : HomSection C W T V := restrict C W T hj (nativeKernelOverFrame K j).hom
  have hh : aj = s • ai := FrameTransport.homFrame_restrict_change C I W hi hj
    (idealOverFrame K i) (idealOverFrame K j) s (idealOverFrame_inv_change K i j)
  have hw : bj = r.val • bi := nativeKernelFrame_hom_change K i j
  have hr : s * r.val = (r⁻¹).val := by
    change (((r ^ 2)⁻¹) * r).val = (r⁻¹).val
    congr 1
    group
  have hc : aj ≫ bj = (r⁻¹).val • (ai ≫ bi) := by
    calc
      _ = (s • ai) ≫ (r.val • bi) := congrArg₂ (fun a b => a ≫ b) hh hw
      _ = s • (ai ≫ (r.val • bi)) := FrameTransport.smul_comp C H W T V _ _ _
      _ = s • (r.val • (ai ≫ bi)) :=
        congrArg (fun t => s • t) (FrameTransport.comp_smul C H W T V _ _ _)
      _ = (s * r.val) • (ai ≫ bi) := smul_smul _ _ _
      _ = _ := congrArg (fun t : Γ(C, V) => t • (ai ≫ bi)) hr
  change restrict C H T hj
      ((overHomFrameIso C I W (idealOverFrame K j)).hom ≫
        (nativeKernelOverFrame K j).hom) =
    (r⁻¹).val • restrict C H T hi
      ((overHomFrameIso C I W (idealOverFrame K i)).hom ≫
        (nativeKernelOverFrame K i).hom)
  calc
    _ = aj ≫ bj := restrict_compose C H W hj _ _
    _ = (r⁻¹).val • (ai ≫ bi) := hc
    _ = _ := congrArg (fun t => (r⁻¹).val • t) (restrict_compose C H W hi _ _).symm

/-- Local isomorphisms from the unchanged positive line to actual Hom(I,W). -/
def positiveLogLocalIso (i : Fin 3) :
    (positiveLine K).over (familyChart K i) ≅ (logExt K).over (familyChart K i) :=
  positiveOriginalOverFrame K i ≪≫ (logOverFrame K i).symm

/-- The local maps agree as entire O-linear arrows on every original overlap. -/
theorem positiveLogLocalIso_compatible (i j : Fin 3) :
    restrict (ProjectiveMarkedSmoothing.Family K) (positiveLine K) (logExt K)
      (inf_le_left : familyChart K i ⊓ familyChart K j ≤ familyChart K i)
      (positiveLogLocalIso K i).hom =
    restrict (ProjectiveMarkedSmoothing.Family K) (positiveLine K) (logExt K)
      (inf_le_right : familyChart K i ⊓ familyChart K j ≤ familyChart K j)
      (positiveLogLocalIso K j).hom := by
  let C := ProjectiveMarkedSmoothing.Family K
  let T := SheafOfModules.unit C.ringCatSheaf
  let V := familyOverlap K i j
  let hi := familyOverlap_le_left K i j
  let hj := familyOverlap_le_right K i j
  change restrict C (positiveLine K) (logExt K) hi (positiveLogLocalIso K i).hom =
    restrict C (positiveLine K) (logExt K) hj (positiveLogLocalIso K j).hom
  calc
    _ = (restrictedFrame C (positiveLine K) (positiveOriginalOverFrame K i) hi).hom ≫
        (restrictedFrame C (logExt K) (logOverFrame K i) hi).inv :=
      restrict_compose C (positiveLine K) T hi _ _
    _ = (restrictedFrame C (positiveLine K) (positiveOriginalOverFrame K j) hj).hom ≫
        (restrictedFrame C (logExt K) (logOverFrame K j) hj).inv :=
      (equal_frame_composites C (positiveLine K) (logExt K) V
        (restrictedFrame C (positiveLine K) (positiveOriginalOverFrame K i) hi)
        (restrictedFrame C (positiveLine K) (positiveOriginalOverFrame K j) hj)
        (restrictedFrame C (logExt K) (logOverFrame K i) hi)
        (restrictedFrame C (logExt K) (logOverFrame K j) hj)
        ((familyOverlapUnit K i j)⁻¹).val (positiveOverFrame_hom_change K i j)
        (logOverFrame_hom_change K i j)).symm
    _ = _ := (restrict_compose C (positiveLine K) T hj _ _).symm

/-- The actual original positive line is the genuine O-linear Hom of original I into W. -/
def positiveLogIso : positiveLine K ≅ logExt K :=
  Classical.choose (exists_globalIso (ProjectiveMarkedSmoothing.Family K)
    (positiveLine K) (logExt K) (familyChart K) (familyCharts_cover K)
    (positiveLogLocalIso K) (positiveLogLocalIso_compatible K))

/-- The global whole arrow retains the internally constructed original-chart arrows. -/
theorem positiveLogIso_hom_over (i : Fin 3) :
    (positiveLogIso K).hom.over (familyChart K i) = (positiveLogLocalIso K i).hom :=
  Classical.choose_spec (exists_globalIso (ProjectiveMarkedSmoothing.Family K)
    (positiveLine K) (logExt K) (familyChart K) (familyCharts_cover K)
    (positiveLogLocalIso K) (positiveLogLocalIso_compatible K)) i

/-- Its inverse is also the unchanged whole local inverse. -/
theorem positiveLogIso_inv_over (i : Fin 3) :
    (positiveLogIso K).inv.over (familyChart K i) = (positiveLogLocalIso K i).inv := by
  have he : (SheafOfModules.overFunctor (ProjectiveMarkedSmoothing.Family K).ringCatSheaf
      (familyChart K i)).mapIso (positiveLogIso K) = positiveLogLocalIso K i :=
    Iso.ext (positiveLogIso_hom_over K i)
  exact congrArg Iso.inv he

/-- The actual positive-to-Hom arrow preserves the entire original coefficient frames. -/
theorem positiveLogIso_over_frame (i : Fin 3) :
    (positiveLogIso K).hom.over (familyChart K i) ≫ (logOverFrame K i).hom =
      (positiveOriginalOverFrame K i).hom := by
  rw [positiveLogIso_hom_over]
  simp only [positiveLogLocalIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

end WP.Geometry.OriginalMarkedLogExt
