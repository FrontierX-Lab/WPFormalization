import Papers.WP.Proof.Geometry.ActualAmbientHomDual
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.LineFrame
universe u
namespace WP.Geometry.ModuleHomSheaf.Gluing
variable (X : Scheme.{u}) (M N : X.Modules)

/-- Genuine maps over the terminal original open are the original global O-linear module
maps. -/
def globalHomEquiv : HomSection X M N ⊤ ≃ (M ⟶ N) where
  toFun φ :=
    { val.app U := φ.val.app (op (Over.mk (homOfLE (show U.unop ≤ ⊤ from le_top))))
      val.naturality {U V} g := by
        let k : Over.mk (homOfLE (show V.unop ≤ (⊤ : X.Opens) from le_top)) ⟶
            Over.mk (homOfLE (show U.unop ≤ (⊤ : X.Opens) from le_top)) :=
          Over.homMk g.unop
        exact φ.val.naturality k.op }
  invFun ψ := ψ.over ⊤
  left_inv φ := by
    ext V x
    let A : Over (⊤ : X.Opens) := V.unop
    have hm : (homOfLE (show A.left ≤ (⊤ : X.Opens) from le_top)) = A.hom :=
      Subsingleton.elim _ _
    change φ.val.app (op (Over.mk (homOfLE (show A.left ≤ ⊤ from le_top)))) x =
      φ.val.app (op A) x
    rw [hm]
    rfl
  right_inv ψ := by
    ext V x
    rfl

/-- Restriction of the actual global map is the genuine original Hom restriction. -/
theorem globalHomEquiv_over (φ : HomSection X M N ⊤) (U : X.Opens) :
    (globalHomEquiv X M N φ).over U = restrict X M N (show U ≤ ⊤ from le_top) φ := by
  have h := congrArg (restrict X M N (show U ≤ ⊤ from le_top))
    ((globalHomEquiv X M N).symm_apply_apply φ)
  exact (restrict_over X (globalHomEquiv X M N φ) le_top).symm.trans h

/-- Actual sheaf gluing of the O-linear Hom supplies a global map, without a realization
input. -/
theorem exists_globalHom {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (s : ∀ i, HomSection X M N (U i))
    (hs : ∀ i j, restrict X M N (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      restrict X M N (inf_le_right : U i ⊓ U j ≤ U j) (s j)) :
    ∃ ψ : M ⟶ N, ∀ i, ψ.over (U i) = s i := by
  let H : TopCat.Sheaf AddCommGrpCat X :=
    ⟨(homSheaf X M N).presheaf, (homSheaf X M N).isSheaf⟩
  have hc : TopCat.Presheaf.IsCompatible H.obj U s := by
    intro i j
    exact hs i j
  obtain ⟨φ, hφ, _⟩ := H.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top)
    (by rw [hU]) s hc
  refine ⟨globalHomEquiv X M N φ, fun i => ?_⟩
  exact (globalHomEquiv_over X M N φ (U i)).trans (hφ i)

/-- The original over-site Hom equivalence sends an over-iso to its actual open-scheme iso. -/
theorem homSectionSchemeEquiv_iso_hom (U : X.Opens) (s : M.over U ≅ N.over U) :
    homSectionSchemeEquiv X M N U s.hom = (schemeOverIso X M N U s).hom := rfl

/-- Genuine compatible local module isos glue to a genuine GLOBAL module iso. -/
theorem exists_globalIso {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (s : ∀ i, M.over (U i) ≅ N.over (U i))
    (hs : ∀ i j, restrict X M N (inf_le_left : U i ⊓ U j ≤ U i) (s i).hom =
      restrict X M N (inf_le_right : U i ⊓ U j ≤ U j) (s j).hom) :
    ∃ ψ : M ≅ N, ∀ i, ψ.hom.over (U i) = (s i).hom := by
  obtain ⟨ψ, hψ⟩ := exists_globalHom X M N U hU (fun i => (s i).hom) hs
  have hlocal (i : ι) : IsIso ((Scheme.Modules.restrictFunctor (U i).ι).map ψ) := by
    have he : (Scheme.Modules.restrictFunctor (U i).ι).map ψ =
        (schemeOverIso X M N (U i) (s i)).hom := by
      calc
        _ = homSectionSchemeEquiv X M N (U i) (ψ.over (U i)) :=
          (homSectionSchemeEquiv_over X ψ (U i)).symm
        _ = homSectionSchemeEquiv X M N (U i) (s i).hom :=
          congrArg (homSectionSchemeEquiv X M N (U i)) (hψ i)
        _ = _ := homSectionSchemeEquiv_iso_hom X M N (U i) (s i)
    rw [he]
    infer_instance
  have := WP.Geometry.ThreeChartLineSheaf.isIso_of_scheme_restrictions ψ U hU hlocal
  exact ⟨asIso ψ, hψ⟩

end WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.Geometry.ModuleHomSheaf.Gluing

/-- Two genuine pairs of unit frames with the SAME scalar transition give the SAME local
map. -/
theorem equal_frame_composites (Z : Scheme.{u}) (A B : Z.Modules) (U : Z.Opens)
    (a₀ a₁ : A.over U ≅ (SheafOfModules.unit Z.ringCatSheaf).over U)
    (b₀ b₁ : B.over U ≅ (SheafOfModules.unit Z.ringCatSheaf).over U) (r : Γ(Z, U))
    (ha : a₁.hom = r • a₀.hom) (hb : b₁.hom = r • b₀.hom) :
    a₁.hom ≫ b₁.inv = a₀.hom ≫ b₀.inv := by
  apply (cancel_mono b₁.hom).mp
  calc
    _ = a₁.hom := by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = r • a₀.hom := ha
    _ = r • ((a₀.hom ≫ b₀.inv) ≫ b₀.hom) :=
      congrArg (fun t => r • t) (by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    _ = (a₀.hom ≫ b₀.inv) ≫ (r • b₀.hom) :=
      (WP.Geometry.OriginalExtAmbientTwist.FrameTransport.comp_smul Z _ _ _ U _ _ _).symm
    _ = _ := congrArg (fun t => (a₀.hom ≫ b₀.inv) ≫ t) hb.symm

end WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.Geometry.OriginalExtAmbientTwist
open WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole WP.Geometry.OriginalMarkedCartier
variable (K : Type) [Field K]

/-- The ORIGINAL native kernel frame restriction is exactly the actual old over-frame. -/
theorem nativeKernelFrame_restrict (U : (ProjectiveMarkedSmoothing.Family K).Opens)
    (i : Fin 3) (hi : U ≤ familyChart K i) :
    restrict (ProjectiveMarkedSmoothing.Family K) (extMatchingKernel K)
      (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf) hi
      (nativeKernelOverFrame K i).hom = (actualOverFrame K U i hi).hom := by
  ext V x
  rfl

/-- The unchanged native unit multiplier is the original O(U)-scalar multiplication. -/
theorem nativeUnitMultiply_eq_smul (U : (ProjectiveMarkedSmoothing.Family K).Opens)
    (r : Γ(ProjectiveMarkedSmoothing.Family K, U)) :
    familyOverMultiply K U r =
    (r • 𝟙 ((SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf).over U) :
      HomSection (ProjectiveMarkedSmoothing.Family K)
        (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf)
        (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf) U) := by
  ext V
  change (1 : Γ(ProjectiveMarkedSmoothing.Family K, V.unop.left)) *
      cartierRes K V.unop.hom.le r =
    (ProjectiveMarkedSmoothing.Family K).presheaf.map V.unop.hom.op r *
      (1 : Γ(ProjectiveMarkedSmoothing.Family K, V.unop.left))
  exact mul_comm _ _

/-- Native W coefficient frames have the ORIGINAL whole Xj/Xi scalar relation. -/
theorem nativeKernelFrame_hom_change (i j : Fin 3) :
    (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (extMatchingKernel K)
      (nativeKernelOverFrame K j) (familyOverlap_le_right K i j)).hom =
    (familyOverlapUnit K i j).val •
      (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (extMatchingKernel K)
        (nativeKernelOverFrame K i) (familyOverlap_le_left K i j)).hom := by
  let C := ProjectiveMarkedSmoothing.Family K
  let T := SheafOfModules.unit C.ringCatSheaf
  let V := familyOverlap K i j
  let hi := familyOverlap_le_left K i j
  let hj := familyOverlap_le_right K i j
  let ai : HomSection C (extMatchingKernel K) T V := (actualOverFrame K V i hi).hom
  let aj : HomSection C (extMatchingKernel K) T V := (actualOverFrame K V j hj).hom
  let r : Γ(C, V) := (familyOverlapUnit K i j).val
  have hr : familyRatioOn K V i j hi = r := by
    have h := nativeRatio_overlap K i j V le_rfl
    change cartierRes K (show V ≤ V from le_rfl) r = familyRatioOn K V i j hi at h
    rw [cartierRes_self] at h
    exact h.symm
  calc
    _ = aj := nativeKernelFrame_restrict K V j hj
    _ = ai ≫ familyOverMultiply K V (familyRatioOn K V i j hi) :=
      actualOverFrame_coordinate_relation K V i j hi hj
    _ = ai ≫ familyOverMultiply K V r := congrArg (fun s => ai ≫ familyOverMultiply K V s) hr
    _ = ai ≫ (r • 𝟙 (T.over V)) :=
      congrArg (fun t => ai ≫ t) (nativeUnitMultiply_eq_smul K V r)
    _ = r • ai := by
      rw [FrameTransport.comp_smul (Z := C), Category.comp_id]
    _ = _ := congrArg (fun t : HomSection C (extMatchingKernel K) T V => r • t)
      (nativeKernelFrame_restrict K V i hi).symm

end WP.Geometry.OriginalExtAmbientTwist

namespace WP.Geometry.OriginalExtAmbientTwist
open WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole WP.Geometry.OriginalMarkedCartier
variable (K : Type) [Field K]

/-- Actual local W-to-N isos use original native and independent ambient frames. -/
def nativeAmbientDualLocalIso (i : Fin 3) :
    (extMatchingKernel K).over (familyChart K i) ≅
      (ambientDualPullback K).over (familyChart K i) :=
  nativeKernelOverFrame K i ≪≫ (ambientDualOverFrame K i).symm

/-- Both internally produced local isos agree on every ORIGINAL overlap, as entire
O-linear maps. -/
theorem nativeAmbientDualLocalIso_compatible (i j : Fin 3) :
    restrict (ProjectiveMarkedSmoothing.Family K) (extMatchingKernel K) (ambientDualPullback K)
      (inf_le_left : familyChart K i ⊓ familyChart K j ≤ familyChart K i)
      (nativeAmbientDualLocalIso K i).hom =
    restrict (ProjectiveMarkedSmoothing.Family K) (extMatchingKernel K) (ambientDualPullback K)
      (inf_le_right : familyChart K i ⊓ familyChart K j ≤ familyChart K j)
      (nativeAmbientDualLocalIso K j).hom := by
  let C := ProjectiveMarkedSmoothing.Family K
  let T := SheafOfModules.unit C.ringCatSheaf
  let V := familyOverlap K i j
  let hi := familyOverlap_le_left K i j
  let hj := familyOverlap_le_right K i j
  change restrict C (extMatchingKernel K) (ambientDualPullback K) hi
      (nativeAmbientDualLocalIso K i).hom =
    restrict C (extMatchingKernel K) (ambientDualPullback K) hj
      (nativeAmbientDualLocalIso K j).hom
  calc
    _ = (restrictedFrame C (extMatchingKernel K) (nativeKernelOverFrame K i) hi).hom ≫
        (restrictedFrame C (ambientDualPullback K) (ambientDualOverFrame K i) hi).inv :=
      restrict_compose C (extMatchingKernel K) T hi _ _
    _ = (restrictedFrame C (extMatchingKernel K) (nativeKernelOverFrame K j) hj).hom ≫
        (restrictedFrame C (ambientDualPullback K) (ambientDualOverFrame K j) hj).inv :=
      (WP.Geometry.ModuleHomSheaf.Gluing.equal_frame_composites C (extMatchingKernel K)
        (ambientDualPullback K) V
        (restrictedFrame C (extMatchingKernel K) (nativeKernelOverFrame K i) hi)
        (restrictedFrame C (extMatchingKernel K) (nativeKernelOverFrame K j) hj)
        (restrictedFrame C (ambientDualPullback K) (ambientDualOverFrame K i) hi)
        (restrictedFrame C (ambientDualPullback K) (ambientDualOverFrame K j) hj)
        (familyOverlapUnit K i j).val (nativeKernelFrame_hom_change K i j)
        (ambientDualOverFrame_hom_change K i j)).symm
    _ = _ := (restrict_compose C (extMatchingKernel K) T hj _ _).symm

/-- The actual native Ext atlas line W is the pullback of the INDEPENDENT ambient O(1) dual. -/
def nativeAmbientDualIso : extMatchingKernel K ≅ ambientDualPullback K :=
  Classical.choose (WP.Geometry.ModuleHomSheaf.Gluing.exists_globalIso
    (ProjectiveMarkedSmoothing.Family K) (extMatchingKernel K) (ambientDualPullback K)
    (familyChart K) (familyCharts_cover K) (nativeAmbientDualLocalIso K)
    (nativeAmbientDualLocalIso_compatible K))

/-- The entire global W-to-N arrow restricts to each internally constructed original local
arrow. -/
theorem nativeAmbientDualIso_hom_over (i : Fin 3) :
    (nativeAmbientDualIso K).hom.over (familyChart K i) = (nativeAmbientDualLocalIso K i).hom :=
  Classical.choose_spec (WP.Geometry.ModuleHomSheaf.Gluing.exists_globalIso
    (ProjectiveMarkedSmoothing.Family K) (extMatchingKernel K) (ambientDualPullback K)
    (familyChart K) (familyCharts_cover K) (nativeAmbientDualLocalIso K)
    (nativeAmbientDualLocalIso_compatible K)) i

/-- The inverse ENTIRE global arrow has the same true original-chart inverse. -/
theorem nativeAmbientDualIso_inv_over (i : Fin 3) :
    (nativeAmbientDualIso K).inv.over (familyChart K i) = (nativeAmbientDualLocalIso K i).inv := by
  have he : (SheafOfModules.overFunctor (ProjectiveMarkedSmoothing.Family K).ringCatSheaf
      (familyChart K i)).mapIso (nativeAmbientDualIso K) = nativeAmbientDualLocalIso K i :=
    Iso.ext (nativeAmbientDualIso_hom_over K i)
  exact congrArg Iso.inv he

/-- Original native W normalization is preserved by the WHOLE global ambient-dual arrow. -/
theorem nativeAmbientDualIso_over_frame (i : Fin 3) :
    (nativeAmbientDualIso K).hom.over (familyChart K i) ≫ (ambientDualOverFrame K i).hom =
      (nativeKernelOverFrame K i).hom := by
  rw [nativeAmbientDualIso_hom_over]
  simp only [nativeAmbientDualLocalIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual W line is also the TRUE O-linear dual of the SAME original positive P. -/
def nativePositiveHomIso : extMatchingKernel K ≅
    homSheaf (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
      (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf) :=
  nativeAmbientDualIso K ≪≫ ambientDualToPositiveHomIso K

end WP.Geometry.OriginalExtAmbientTwist

namespace WP.Geometry.ModuleHomSheaf.Gluing

/-- A true over-site unit frame transported to the actual structure module on the open
scheme. -/
def unitFrameToScheme (X : Scheme.{u}) (M : X.Modules) (U : X.Opens)
    (e : M.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U) :
    M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  schemeOverIso X M (SheafOfModules.unit X.ringCatSheaf) U e ≪≫ Scheme.Modules.restrictUnitIso U.ι

/-- The original over-map component is the actual scheme-unit frame component. -/
theorem unitFrameToScheme_app (X : Scheme.{u}) (M : X.Modules) (U : X.Opens)
    (e : M.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U)
    (V : U.toScheme.Opens) (x : Γ(M.restrict U.ι, V)) :
    Scheme.Modules.Hom.app (unitFrameToScheme X M U e).hom V x =
      e.hom.val.app (op (Over.mk (homOfLE (U.ι_image_le V)))) x := by
  calc
    _ = Scheme.Modules.Hom.app (Scheme.Modules.restrictUnitIso U.ι).hom V
        (Scheme.Modules.Hom.app (schemeOverIso X M (SheafOfModules.unit X.ringCatSheaf) U e).hom
          V x) := schemeHom_comp_apply _ _ V x
    _ = Scheme.Modules.Hom.app (Scheme.Modules.restrictUnitIso U.ι).hom V
        (overMapValue X M (SheafOfModules.unit X.ringCatSheaf) U e.hom (U.ι_image_le V) x) :=
      congrArg (fun r => Scheme.Modules.Hom.app (Scheme.Modules.restrictUnitIso U.ι).hom V r)
        (schemeOverIso_app X M (SheafOfModules.unit X.ringCatSheaf) U e V x)
    _ = _ := unitRestriction_app X U V _

/-- An original whole over-frame square transports to the entire actual open-scheme square. -/
theorem unitFrameToScheme_naturality (X : Scheme.{u}) (M N : X.Modules) (U : X.Opens)
    (φ : M ⟶ N) (a : M.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U)
    (b : N.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U)
    (h : φ.over U ≫ b.hom = a.hom) :
    (Scheme.Modules.restrictFunctor U.ι).map φ ≫ (unitFrameToScheme X N U b).hom =
      (unitFrameToScheme X M U a).hom := by
  have he := congrArg (homSectionSchemeEquiv X M (SheafOfModules.unit X.ringCatSheaf) U) h
  rw [homSectionSchemeEquiv_comp, homSectionSchemeEquiv_over,
    homSectionSchemeEquiv_iso_hom, homSectionSchemeEquiv_iso_hom] at he
  simpa only [unitFrameToScheme, Iso.trans_hom, Category.assoc] using
    congrArg (fun t => t ≫ (Scheme.Modules.restrictUnitIso U.ι).hom) he

/-- Ordinary naturality of a functor comparison transports a proved whole frame square. -/
theorem whiskered_frame_naturality {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ E} {G : C ⥤ D} {H : D ⥤ E} (κ : F ≅ G ⋙ H)
    {M N : C} {U : D} {V : E} (φ : M ⟶ N) (a : G.obj M ⟶ U) (b : G.obj N ⟶ U)
    (h : G.map φ ≫ b = a) (t : H.obj U ⟶ V) :
    F.map φ ≫ κ.hom.app N ≫ H.map b ≫ t = κ.hom.app M ≫ H.map a ≫ t := by
  rw [κ.hom.naturality_assoc φ]
  change κ.hom.app M ≫ H.map (G.map φ) ≫ H.map b ≫ t = _
  rw [← Functor.map_comp_assoc, h]

end WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.Geometry.OriginalExtAmbientTwist
open WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ModuleHomSheaf.Gluing
variable (K : Type) [Field K]

/-- Independent ambient-dual scheme frames, obtained from the independently constructed N. -/
def ambientDualSchemeFrame (i : Fin 3) :
    (ambientDualPullback K).restrict (familyChart K i).ι ≅
      SheafOfModules.unit (familyChart K i).toScheme.ringCatSheaf :=
  unitFrameToScheme (ProjectiveMarkedSmoothing.Family K) (ambientDualPullback K)
    (familyChart K i) (ambientDualOverFrame K i)

/-- The original native scheme frame is exactly its genuine over-site frame transport. -/
theorem nativeUnitFrameToScheme_eq (i : Fin 3) :
    unitFrameToScheme (ProjectiveMarkedSmoothing.Family K) (extMatchingKernel K)
      (familyChart K i) (nativeKernelOverFrame K i) = nativeKernelRestrictionFrame K i := by
  apply Iso.ext
  apply schemeHom_ext_apply
  intro V x
  exact (unitFrameToScheme_app (ProjectiveMarkedSmoothing.Family K) (extMatchingKernel K)
    (familyChart K i) (nativeKernelOverFrame K i) V x).trans
      (nativeKernelRestrictionFrame_app K i V x).symm

/-- The ENTIRE actual W-to-N map preserves the original scheme frame, without a scalar-
only check. -/
theorem nativeAmbientDualIso_scheme_frame (i : Fin 3) :
    (Scheme.Modules.restrictFunctor (familyChart K i).ι).map (nativeAmbientDualIso K).hom ≫
      (ambientDualSchemeFrame K i).hom = (nativeKernelRestrictionFrame K i).hom :=
  (unitFrameToScheme_naturality (ProjectiveMarkedSmoothing.Family K) (extMatchingKernel K)
    (ambientDualPullback K) (familyChart K i) (nativeAmbientDualIso K).hom
    (nativeKernelOverFrame K i) (ambientDualOverFrame K i)
    (nativeAmbientDualIso_over_frame K i)).trans
      (congrArg Iso.hom (nativeUnitFrameToScheme_eq K i))

end WP.Geometry.OriginalExtAmbientTwist

namespace WP.Geometry.OriginalExtAmbientTwist
open WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ModuleHomSheaf.Gluing
variable (K : Type) [Field K]

/-- The ORIGINAL native Spec chart triangle gives one actual comparison of restriction
functors. -/
def nativeRestrictionKappa (i : Fin 3) :
    Scheme.Modules.restrictFunctor (nativeChart K i) ≅
      Scheme.Modules.restrictFunctor (familyChart K i).ι ⋙
        Scheme.Modules.restrictFunctor (nativeAtlasOpenIso K i).hom :=
  Scheme.Modules.restrictFunctorCongr (nativeAtlasOpenIso_triangle K i).symm ≪≫
    Scheme.Modules.restrictFunctorComp (nativeAtlasOpenIso K i).hom (familyChart K i).ι

/-- Genuine native Ext atlas identification from an independently proved actual scheme-
unit frame. -/
def nativeAtlasFromFrame (M : (ProjectiveMarkedSmoothing.Family K).Modules) (i : Fin 3)
    (e : M.restrict (familyChart K i).ι ≅
      SheafOfModules.unit (familyChart K i).toScheme.ringCatSheaf) :
    M.restrict (nativeChart K i) ≅ familyTildeExt K i :=
  (nativeRestrictionKappa K i).app M ≪≫
    (Scheme.Modules.restrictFunctor (nativeAtlasOpenIso K i).hom).mapIso e ≪≫
    Scheme.Modules.restrictUnitIso (nativeAtlasOpenIso K i).hom ≪≫
      (familyTildeOrientedExtFrame K i).symm

/-- The frame construction reproduces the unchanged ORIGINAL beta isomorphism in its
entirety. -/
theorem nativeAtlasFromFrame_original (i : Fin 3) :
    nativeAtlasFromFrame K (extMatchingKernel K) i (nativeKernelRestrictionFrame K i) =
      nativeAtlasExtIso K i := rfl

/-- The independently constructed native atlas operation preserves a proved whole frame
square. -/
theorem nativeAtlasFromFrame_naturality (M N : (ProjectiveMarkedSmoothing.Family K).Modules)
    (i : Fin 3) (φ : M ⟶ N)
    (a : M.restrict (familyChart K i).ι ≅
      SheafOfModules.unit (familyChart K i).toScheme.ringCatSheaf)
    (b : N.restrict (familyChart K i).ι ≅
      SheafOfModules.unit (familyChart K i).toScheme.ringCatSheaf)
    (h : (Scheme.Modules.restrictFunctor (familyChart K i).ι).map φ ≫ b.hom = a.hom) :
    (Scheme.Modules.restrictFunctor (nativeChart K i)).map φ ≫
      (nativeAtlasFromFrame K N i b).hom = (nativeAtlasFromFrame K M i a).hom := by
  have he := whiskered_frame_naturality (nativeRestrictionKappa K i) φ a.hom b.hom h
    ((Scheme.Modules.restrictUnitIso (nativeAtlasOpenIso K i).hom).hom ≫
      (familyTildeOrientedExtFrame K i).inv)
  simpa only [nativeAtlasFromFrame, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc] using he

/-- Independent N-to-native-Ext beta, using original native maps and original oriented Ext
frames. -/
def ambientNativeAtlasExtIso (i : Fin 3) :
    (ambientDualPullback K).restrict (nativeChart K i) ≅ familyTildeExt K i :=
  nativeAtlasFromFrame K (ambientDualPullback K) i (ambientDualSchemeFrame K i)

/-- The actual GLOBAL W-to-ambient-dual map commutes with the ORIGINAL beta as a WHOLE
arrow. -/
theorem nativeAmbientDualIso_native_beta (i : Fin 3) :
    (Scheme.Modules.restrictFunctor (nativeChart K i)).map (nativeAmbientDualIso K).hom ≫
      (ambientNativeAtlasExtIso K i).hom = (nativeAtlasExtIso K i).hom :=
  (nativeAtlasFromFrame_naturality K (extMatchingKernel K) (ambientDualPullback K) i
    (nativeAmbientDualIso K).hom (nativeKernelRestrictionFrame K i) (ambientDualSchemeFrame K i)
    (nativeAmbientDualIso_scheme_frame K i)).trans
      (congrArg Iso.hom (nativeAtlasFromFrame_original K i))

end WP.Geometry.OriginalExtAmbientTwist

namespace WP.Geometry.ModuleHomSheaf.Gluing

/-- Actual restriction of an atlas iso is natural for any proved whole atlas-arrow square. -/
theorem restrictedAtlas_naturality {A B D : Scheme.{u}}
    (a : A ⟶ D) (c : A ⟶ B) (d : B ⟶ D)
    [IsOpenImmersion a] [IsOpenImmersion c] [IsOpenImmersion d] (ha : a = c ≫ d)
    (M N : D.Modules) (E : B.Modules) (φ : M ⟶ N)
    (α : M.restrict d ≅ E) (β : N.restrict d ≅ E)
    (h : (Scheme.Modules.restrictFunctor d).map φ ≫ β.hom = α.hom) :
    (Scheme.Modules.restrictFunctor a).map φ ≫
      (WP.Geometry.NativeExtWhole.genericRestrictedAtlasIso a c d ha N E β).hom =
    (WP.Geometry.NativeExtWhole.genericRestrictedAtlasIso a c d ha M E α).hom := by
  let κ := Scheme.Modules.restrictFunctorCongr ha ≪≫ Scheme.Modules.restrictFunctorComp c d
  have he := whiskered_frame_naturality κ φ α.hom β.hom h (𝟙 (E.restrict c))
  simpa only [WP.Geometry.NativeExtWhole.genericRestrictedAtlasIso, κ,
    Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, Functor.mapIso_hom,
    Category.assoc, Category.comp_id] using he

end WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.Geometry.OriginalExtAmbientTwist
open WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ModuleHomSheaf.Gluing
variable (K : Type) [Field K]

/-- The independently constructed N atlas arrow restricted along the ORIGINAL native open
square. -/
def ambientNativeAtlasOverlapIso (i : Fin 3) (U : (ProjectiveMarkedSmoothing.Family K).Opens)
    (hi : U ≤ familyChart K i) :
    (ambientDualPullback K).restrict U.ι ≅
      (familyTildeExt K i).restrict (nativeOpenChartMap K i U hi) :=
  genericRestrictedAtlasIso U.ι (nativeOpenChartMap K i U hi) (nativeChart K i)
    (nativeOpenChartMap_triangle K i U hi).symm (ambientDualPullback K) (familyTildeExt K i)
    (ambientNativeAtlasExtIso K i)

/-- The actual global W-to-N isomorphism preserves EVERY whole original restricted beta
arrow. -/
theorem nativeAmbientDualIso_overlap_beta (i : Fin 3)
    (U : (ProjectiveMarkedSmoothing.Family K).Opens) (hi : U ≤ familyChart K i) :
    (Scheme.Modules.restrictFunctor U.ι).map (nativeAmbientDualIso K).hom ≫
      (ambientNativeAtlasOverlapIso K i U hi).hom = (nativeAtlasOverlapIso K i U hi).hom :=
  restrictedAtlas_naturality U.ι (nativeOpenChartMap K i U hi) (nativeChart K i)
    (nativeOpenChartMap_triangle K i U hi).symm (extMatchingKernel K) (ambientDualPullback K)
    (familyTildeExt K i) (nativeAmbientDualIso K).hom (nativeAtlasExtIso K i)
    (ambientNativeAtlasExtIso K i) (nativeAmbientDualIso_native_beta K i)

/-- Independent ambient-dual betas commute with the UNCHANGED actual stock-derived tau
arrows. -/
theorem ambientNativeOverlap_whole_commutes (a : Fin 3) :
    (ambientNativeAtlasOverlapIso K (overlapTarget a) (nativeOverlap K a)
      (overlapLeTarget K a)).hom ≫ actualNativeOverlapSheafTransition K a =
    (ambientNativeAtlasOverlapIso K (overlapSource a) (nativeOverlap K a)
      (overlapLeSource K a)).hom := by
  let e := (Scheme.Modules.restrictFunctor (nativeOverlap K a).ι).mapIso (nativeAmbientDualIso K)
  apply (cancel_epi e.hom).mp
  calc
    _ = (e.hom ≫ (ambientNativeAtlasOverlapIso K (overlapTarget a) (nativeOverlap K a)
        (overlapLeTarget K a)).hom) ≫ actualNativeOverlapSheafTransition K a :=
      (Category.assoc _ _ _).symm
    _ = (nativeAtlasOverlapIso K (overlapTarget a) (nativeOverlap K a)
        (overlapLeTarget K a)).hom ≫ actualNativeOverlapSheafTransition K a :=
      congrArg (fun t => t ≫ actualNativeOverlapSheafTransition K a)
        (nativeAmbientDualIso_overlap_beta K _ _ _)
    _ = (nativeAtlasOverlapIso K (overlapSource a) (nativeOverlap K a)
        (overlapLeSource K a)).hom := nativeAtlasOverlapIso_whole_commutes K a
    _ = _ := (nativeAmbientDualIso_overlap_beta K _ _ _).symm

/-- Transport the ACTUAL original tau, using independently produced N betas on the SAME
overlap. -/
def ambientNativeOverlapTransport (a : Fin 3) :
    (ambientDualPullback K).restrict (nativeOverlap K a).ι ⟶
      (ambientDualPullback K).restrict (nativeOverlap K a).ι :=
  (ambientNativeAtlasOverlapIso K (overlapTarget a) (nativeOverlap K a)
    (overlapLeTarget K a)).hom ≫ actualNativeOverlapSheafTransition K a ≫
    (ambientNativeAtlasOverlapIso K (overlapSource a) (nativeOverlap K a)
      (overlapLeSource K a)).inv

theorem ambientNativeOverlapTransport_eq_id (a : Fin 3) :
    ambientNativeOverlapTransport K a = 𝟙 _ := by
  unfold ambientNativeOverlapTransport
  rw [← Category.assoc, ambientNativeOverlap_whole_commutes, Iso.hom_inv_id]

/-- The actual open restriction comparison for the independently defined SAME N. -/
def ambientOpenKappa (a : Fin 3) (U : (ProjectiveMarkedSmoothing.Family K).Opens)
    (hU : U ≤ nativeOverlap K a) :
    (ambientDualPullback K).restrict U.ι ≅
      ((ambientDualPullback K).restrict (nativeOverlap K a).ι).restrict
        ((ProjectiveMarkedSmoothing.Family K).homOfLE hU) :=
  (Scheme.Modules.restrictFunctorCongr
    (Scheme.homOfLE_ι (ProjectiveMarkedSmoothing.Family K) hU).symm).app _ ≪≫
    (Scheme.Modules.restrictFunctorComp ((ProjectiveMarkedSmoothing.Family K).homOfLE hU)
      (nativeOverlap K a).ι).app _

/-- Actual tau restriction transported by the TRUE restriction kappa to the SAME N|U. -/
def ambientNativeOverlapRestriction (a : Fin 3) (U : (ProjectiveMarkedSmoothing.Family K).Opens)
    (hU : U ≤ nativeOverlap K a) :
    (ambientDualPullback K).restrict U.ι ⟶ (ambientDualPullback K).restrict U.ι :=
  (ambientOpenKappa K a U hU).hom ≫
    (Scheme.Modules.restrictFunctor ((ProjectiveMarkedSmoothing.Family K).homOfLE hU)).map
      (ambientNativeOverlapTransport K a) ≫ (ambientOpenKappa K a U hU).inv

theorem ambientNativeOverlapRestriction_eq_id (a : Fin 3)
    (U : (ProjectiveMarkedSmoothing.Family K).Opens) (hU : U ≤ nativeOverlap K a) :
    ambientNativeOverlapRestriction K a U hU = 𝟙 _ := by
  unfold ambientNativeOverlapRestriction
  rw [ambientNativeOverlapTransport_eq_id, CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Iso.hom_inv_id]

/-- WHOLE-Hom triple compatibility of the actual original taus on the SAME independent N|U. -/
theorem ambientNativeTripleWholeHom (U : (ProjectiveMarkedSmoothing.Family K).Opens)
    (hXY : U ≤ nativeOverlap K 0) (hXZ : U ≤ nativeOverlap K 1) (hYZ : U ≤ nativeOverlap K 2) :
    ambientNativeOverlapRestriction K 2 U hYZ ≫ ambientNativeOverlapRestriction K 0 U hXY =
      ambientNativeOverlapRestriction K 1 U hXZ := by
  rw [ambientNativeOverlapRestriction_eq_id, ambientNativeOverlapRestriction_eq_id,
    ambientNativeOverlapRestriction_eq_id, Category.id_comp]

end WP.Geometry.OriginalExtAmbientTwist

namespace WP.Geometry.ModuleHomSheaf.Gluing

/-- The true Hom coefficient is actual evaluation at the inverse-frame unit generator. -/
theorem frameCoefficient_evaluation_generator (X : Scheme.{u}) (A : X.Modules) (U : X.Opens)
    (e : A.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U)
    {V : X.Opens} (h : V ≤ U)
    (φ : HomSection X A (SheafOfModules.unit X.ringCatSheaf) V) :
    frameCoefficientEquiv X A (SheafOfModules.unit X.ringCatSheaf) e h φ =
      WP.Geometry.ModuleHomSheaf.evaluation X A (SheafOfModules.unit X.ringCatSheaf) V φ
        (e.inv.val.app (op (Over.mk (homOfLE h))) (1 : Γ(X, V))) := by
  rw [frameCoefficientEquiv_apply, unitSectionEquiv_apply]
  change φ.val.app (op (Over.mk (𝟙 V)))
      ((restrict X _ A h e.inv).val.app (op (Over.mk (𝟙 V))) (1 : Γ(X, V))) = _
  rw [restrict_app]
  change φ.val.app (op (Over.mk (𝟙 V)))
    (e.inv.val.app (op (Over.mk (𝟙 V ≫ homOfLE h))) (1 : Γ(X, V))) = _
  rw [Category.id_comp]
  rfl

/-- A proved WHOLE unit-frame square forces the genuine generator pairing to be exactly one. -/
theorem normalized_generator_pairing (X : Scheme.{u}) (M A : X.Modules) (U : X.Opens)
    (m : M.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U)
    (a : A.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U)
    (φ : M ⟶ homSheaf X A (SheafOfModules.unit X.ringCatSheaf))
    (hφ : φ.over U ≫ (overHomFrameIso X A (SheafOfModules.unit X.ringCatSheaf) a).hom = m.hom)
    {V : X.Opens} (h : V ≤ U) :
    WP.Geometry.ModuleHomSheaf.evaluation X A (SheafOfModules.unit X.ringCatSheaf) V
      (φ.app V (m.inv.val.app (op (Over.mk (homOfLE h))) (1 : Γ(X, V))))
      (a.inv.val.app (op (Over.mk (homOfLE h))) (1 : Γ(X, V))) = (1 : Γ(X, V)) := by
  have he : m.inv ≫ φ.over U ≫
      (overHomFrameIso X A (SheafOfModules.unit X.ringCatSheaf) a).hom = 𝟙 _ := by
    rw [hφ, Iso.inv_hom_id]
  have hv := congrArg (fun t : HomSection X (SheafOfModules.unit X.ringCatSheaf)
      (SheafOfModules.unit X.ringCatSheaf) U =>
    t.val.app (op (Over.mk (homOfLE h))) (1 : Γ(X, V))) he
  change frameCoefficientEquiv X A (SheafOfModules.unit X.ringCatSheaf) a h
    (φ.app V (m.inv.val.app (op (Over.mk (homOfLE h))) (1 : Γ(X, V)))) = (1 : Γ(X, V)) at hv
  exact (frameCoefficient_evaluation_generator X A U a h _).symm.trans hv

end WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.Geometry.OriginalExtAmbientTwist
open WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ModuleHomSheaf.Gluing
variable (K : Type) [Field K]

/-- The WHOLE original W-to-true-dual arrow preserves the actual P inverse-frame
normalization. -/
theorem nativePositiveHomIso_over_frame (i : Fin 3) :
    (nativePositiveHomIso K).hom.over (familyChart K i) ≫ (dualPositiveOverFrame K i).hom =
      (nativeKernelOverFrame K i).hom := by
  change (SheafOfModules.overFunctor (ProjectiveMarkedSmoothing.Family K).ringCatSheaf
      (familyChart K i)).map
      ((nativeAmbientDualIso K).hom ≫ (ambientDualToPositiveHomIso K).hom) ≫
        (dualPositiveOverFrame K i).hom = _
  rw [CategoryTheory.Functor.map_comp, Category.assoc]
  exact nativeAmbientDualIso_over_frame K i

/-- Actual native W generator and actual original positive generator pair to ONE on each
subopen. -/
theorem nativePositiveHomIso_generator_pairing (i : Fin 3)
    (V : (ProjectiveMarkedSmoothing.Family K).Opens) (h : V ≤ familyChart K i) :
    WP.Geometry.ModuleHomSheaf.evaluation (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
      (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf) V
      ((nativePositiveHomIso K).hom.app V
        ((nativeKernelOverFrame K i).inv.val.app (op (Over.mk (homOfLE h)))
          (1 : Γ(ProjectiveMarkedSmoothing.Family K, V))))
      ((positiveOriginalOverFrame K i).inv.val.app (op (Over.mk (homOfLE h)))
        (1 : Γ(ProjectiveMarkedSmoothing.Family K, V))) =
      (1 : Γ(ProjectiveMarkedSmoothing.Family K, V)) :=
  normalized_generator_pairing (ProjectiveMarkedSmoothing.Family K) (extMatchingKernel K)
    (positiveLine K) (familyChart K i) (nativeKernelOverFrame K i) (positiveOriginalOverFrame K i)
    (nativePositiveHomIso K).hom (nativePositiveHomIso_over_frame K i) h

end WP.Geometry.OriginalExtAmbientTwist
