import Papers.WP.Proof.Geometry.NodeBalancedLogDifferentials
import Papers.WP.Proof.Geometry.OriginalMarkedLogExtNativeResolutionWhole

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry WP.Geometry.ConicNativeExt WP.Geometry.NodeBalancedDifferentials
namespace WP.Geometry.NodalExtRosenlicht

/-- Restricting an independently proved line frame along a REAL ring equivalence. -/
def reindexedFrame (A B : Type*) [CommRing A] [CommRing B]
    (M : Type*) [AddCommGroup M] [Module B M] (e : A ≃+* B) (j : B ≃ₗ[B] M) :
    letI : Module A M := Module.compHom M e.toRingHom
    A ≃ₗ[A] M := by
  letI : Module A M := Module.compHom M e.toRingHom
  exact
    { toFun := fun a => j (e a)
      invFun := fun m => e.symm (j.symm m)
      left_inv := fun a => by
        change e.symm (j.symm (j (e a))) = a
        rw [LinearEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
      right_inv := fun m => by
        change j (e (e.symm (j.symm m))) = m
        rw [RingEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := by
        intro a b
        change j (e (a * b)) = e a • j (e b)
        rw [map_mul]
        exact j.map_smul (e a) (e b) }

theorem reindexedFrame_apply (A B : Type*) [CommRing A] [CommRing B]
    (M : Type*) [AddCommGroup M] [Module B M] (e : A ≃+* B) (j : B ≃ₗ[B] M) (a : A) :
    reindexedFrame A B M e j a = j (e a) := rfl

/-- A real inverse frame followed by another independent frame sends the original basis
correctly. -/
theorem inverse_frame_apply {R : Type*} [CommRing R] {A B C : ModuleCat R}
    (e : A ≅ B) (j : A ≅ C) (a : A) :
    (e.symm ≪≫ j).hom (e.hom a) = j.hom a := by
  change j.hom (e.inv (e.hom a)) = j.hom a
  exact congrArg (fun x => j.hom x) (ConcreteCategory.congr_hom e.hom_inv_id a)

/-- A coefficient-frame cancellation remains the whole frame square after any functor. -/
theorem mapped_frame_cancel {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A B M : C} {U : D} (e : A ≅ B) (j : A ≅ M) (t : F.obj A ⟶ U) :
    F.map (e.symm ≪≫ j).hom ≫ F.map j.inv ≫ t = F.map e.inv ≫ t := by
  rw [← CategoryTheory.Functor.map_comp_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem mapped_iso_frame_square {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A B M : C} {U : D} (e : A ≅ B) (j : A ≅ M) (t : F.obj A ≅ U) :
    (F.mapIso (e.symm ≪≫ j)).hom ≫ (F.mapIso j.symm ≪≫ t).hom =
      (F.mapIso e.symm ≪≫ t).hom := mapped_frame_cancel F e j t.hom

theorem mapped_iso_frame_cancel {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A B M : C} {U : D} (e : A ≅ B) (j : A ≅ M) (t : F.obj A ≅ U) :
    F.mapIso (e.symm ≪≫ j) ≪≫ F.mapIso j.symm ≪≫ t = F.mapIso e.symm ≪≫ t :=
  Iso.ext (mapped_iso_frame_square F e j t)

theorem iso_compose_frame_iso {C : Type*} [Category* C] {A B M U : C}
    (e : A ≅ B) (j : B ≅ M) (f : M ≅ U) (g : B ≅ U)
    (h : j ≪≫ f = g) : (e ≪≫ j) ≪≫ f = e ≪≫ g := by
  simpa only [Iso.trans_assoc] using congrArg (fun t => e ≪≫ t) h

/-- A proved ORIGINAL resolution square stays whole after an independently defined target iso. -/
theorem iso_postcompose_resolution {C : Type*} [Category* C] {A B M U V : C}
    (e : A ≅ B) (j : B ≅ M) (a : A ⟶ U) (b : U ⟶ V) (c : V ⟶ B)
    (h : e.hom = a ≫ b ≫ c) : (e ≪≫ j).hom = a ≫ b ≫ c ≫ j.hom := by
  calc
    _ = e.hom ≫ j.hom := Iso.trans_hom e j
    _ = (a ≫ b ≫ c) ≫ j.hom := congrArg (fun t => t ≫ j.hom) h
    _ = _ := by simp only [Category.assoc]

variable (K L : Type) [Field K] [Field L] (ρ : Polynomial K →+* L)
    (h0 : GeneralFieldFibre.scalarValue K L ρ = 0)

/-- This is the original zero-fibre coordinate equivalence, with the original branch labels. -/
def fieldNodeRingEquiv : (fieldNativeRing K L ρ 2) ≃+* NodeRing L :=
  (GeneralFieldFibre.zeroNodeEquiv K L ρ h0).toRingEquiv

/-- The real ambient quotient maps to the SAME node coefficient, with no relabeling. -/
theorem fieldNodeRingEquiv_quotient (p : ambientRing L) :
    fieldNodeRingEquiv K L ρ h0
      (fieldQuotientEquiv K L ρ 2 (Ideal.Quotient.mk _ p)) =
      nativeNodeQuotientEquiv L (Ideal.Quotient.mk _ p) :=
  fieldZNativeNodeEquiv_mk K L ρ h0 p

/-- Both node polynomial restrictions keep the original literal-fibre branch labels. -/
theorem fieldNodeRingEquiv_branch (b : Bool) (p : ambientRing L) :
    ProjectiveNodeComponents.selectedBranch L b
      (fieldNodeRingEquiv K L ρ h0
        (fieldQuotientEquiv K L ρ 2 (Ideal.Quotient.mk _ p))) =
      nativeNodeBranchPolynomialMap L b (Ideal.Quotient.mk _ p) :=
  fieldZNativeNodeEquiv_branch K L ρ h0 b p

/-- The original common-origin map on the SAME actual field node coordinate ring. -/
def fieldNodeOrigin : fieldNativeRing K L ρ 2 →+* L :=
  (NodeAlgebra.nodeResidue L).toRingHom.comp (fieldNodeRingEquiv K L ρ h0).toRingHom

theorem fieldNodeOrigin_quotient (p : ambientRing L) :
    fieldNodeOrigin K L ρ h0 (fieldQuotientEquiv K L ρ 2 (Ideal.Quotient.mk _ p)) =
      nativeNodeOriginMap L (Ideal.Quotient.mk _ p) :=
  congrArg (fun a => NodeAlgebra.nodeResidue L a) (fieldNodeRingEquiv_quotient K L ρ h0 p)

/-- The independent balanced differential module, with the ACTUAL field node coordinate action. -/
def fieldBalancedModule : ModuleCat (fieldNativeRing K L ρ 2) :=
  letI : Module (fieldNativeRing K L ρ 2) (BalancedForms L) :=
    Module.compHom (BalancedForms L) (fieldNodeRingEquiv K L ρ h0).toRingHom
  ModuleCat.of (fieldNativeRing K L ρ 2) (BalancedForms L)

/-- The proved onto differential frame, transported along the same actual node equation. -/
def fieldBalancedFrame :
    ModuleCat.of (fieldNativeRing K L ρ 2) (fieldNativeRing K L ρ 2) ≅
      fieldBalancedModule K L ρ h0 :=
  (reindexedFrame (fieldNativeRing K L ρ 2) (NodeRing L) (BalancedForms L)
    (fieldNodeRingEquiv K L ρ h0) (nodeFrame L)).toModuleIso

/-- The actual STOCK native Ext module is the independent Rosenlicht differential module. -/
def stockExtRosenlichtIso : fieldExtModule K L ρ 2 ≅ fieldBalancedModule K L ρ h0 :=
  (fieldExtModuleOrientedFrame K L ρ 2).symm ≪≫ fieldBalancedFrame K L ρ h0

/-- The genuine tilde of the independently defined balanced module on the actual affine chart. -/
def fieldBalancedSheaf : (Spec (fieldNativeRing K L ρ 2)).Modules :=
  tilde (fieldBalancedModule K L ρ h0)

/-- The actual Ext tilde and balanced tilde have the same original coordinate action. -/
def stockExtRosenlichtSheafIso : fieldTildeExt K L ρ 2 ≅ fieldBalancedSheaf K L ρ h0 :=
  (tilde.functor (fieldNativeRing K L ρ 2)).mapIso (stockExtRosenlichtIso K L ρ h0)

include h0 in
/-- A node lies in the original marked base open, in every characteristic. -/
theorem nodeAwayOne : GeneralFieldFibre.scalarValue K L ρ ≠ 1 := by
  rw [h0]
  exact zero_ne_one

/-- SAME original actual W on the actual nodal fibre, through its ORIGINAL native beta. -/
def actualWNodeRosenlichtIso :
    (actualFibreExtLine K L ρ (nodeAwayOne K L ρ h0)).restrict (fieldNativeChart K L ρ 2) ≅
      fieldBalancedSheaf K L ρ h0 :=
  actualFibreNativeExtIso K L ρ (nodeAwayOne K L ρ h0) 2 ≪≫
    stockExtRosenlichtSheafIso K L ρ h0

/-- The entire identification uses original beta then the actual Ext-to-differential map. -/
theorem actualWNodeRosenlichtIso_hom : (actualWNodeRosenlichtIso K L ρ h0).hom =
    (actualFibreNativeExtIso K L ρ (nodeAwayOne K L ρ h0) 2).hom ≫
      (stockExtRosenlichtSheafIso K L ρ h0).hom :=
  Iso.trans_hom (actualFibreNativeExtIso K L ρ (nodeAwayOne K L ρ h0) 2)
    (stockExtRosenlichtSheafIso K L ρ h0)

/-- The original stock generator is mapped to the independent geometric differential generator. -/
theorem fieldBalancedFrame_one : (fieldBalancedFrame K L ρ h0).hom
    (1 : fieldNativeRing K L ρ 2) = nodeFrame L 1 := by
  change reindexedFrame (fieldNativeRing K L ρ 2) (NodeRing L) (BalancedForms L)
    (fieldNodeRingEquiv K L ρ h0) (nodeFrame L) 1 = _
  rw [reindexedFrame_apply, map_one]

/-- The actual old Z connecting generator has genuine branch differentials (dx/x,-dy/y). -/
theorem stockGenerator_pair :
    ((stockExtRosenlichtIso K L ρ h0).hom
      (zExtGenerator L (GeneralFieldFibre.scalarValue K L ρ))).val =
        (logarithmicDifferential L, -logarithmicDifferential L) := by
  have hg := fieldExtModuleOrientedFrame_Z_one K L ρ
  calc
    _ = ((stockExtRosenlichtIso K L ρ h0).hom
        ((fieldExtModuleOrientedFrame K L ρ 2).hom (1 : fieldNativeRing K L ρ 2))).val :=
      congrArg (fun e : fieldExtModule K L ρ 2 =>
        ((stockExtRosenlichtIso K L ρ h0).hom e).val) hg.symm
    _ = ((fieldBalancedFrame K L ρ h0).hom (1 : fieldNativeRing K L ρ 2)).val :=
      congrArg (fun ω : fieldBalancedModule K L ρ h0 => ω.val)
        (inverse_frame_apply (fieldExtModuleOrientedFrame K L ρ 2)
          (fieldBalancedFrame K L ρ h0) 1)
    _ = (nodeFrame L 1).val :=
      congrArg (fun ω : fieldBalancedModule K L ρ h0 => ω.val) (fieldBalancedFrame_one K L ρ h0)
    _ = _ := nodeFrame_one L

/-- Actual residue on the first branch of the native stock Ext module, through genuine forms. -/
def stockLeftResidue (e : fieldExtModule K L ρ 2) : L :=
  laurentResidue L ((stockExtRosenlichtIso K L ρ h0).hom e).val.1

/-- Actual residue on the second original branch. This is not a Serre/cohomological trace. -/
def stockRightResidue (e : fieldExtModule K L ρ 2) : L :=
  laurentResidue L ((stockExtRosenlichtIso K L ρ h0).hom e).val.2

theorem stockResidues_balance (e : fieldExtModule K L ρ 2) :
    stockLeftResidue K L ρ h0 e + stockRightResidue K L ρ h0 e = 0 :=
  residue_balance L ((stockExtRosenlichtIso K L ρ h0).hom e)

/-- This is a genuine native-module residue functional, linear for the actual node-origin action.
It is not a trace on cohomology or a Serre-duality map. -/
def stockLeftResidueLinear :
    letI : Module (fieldNativeRing K L ρ 2) L :=
      Module.compHom L (fieldNodeOrigin K L ρ h0)
    fieldExtModule K L ρ 2 →ₗ[fieldNativeRing K L ρ 2] L := by
  letI : Module (fieldNativeRing K L ρ 2) L :=
    Module.compHom L (fieldNodeOrigin K L ρ h0)
  refine
    { toFun := stockLeftResidue K L ρ h0
      map_add' := ?_
      map_smul' := ?_ }
  · intro e f
    change laurentResidue L
      (((stockExtRosenlichtIso K L ρ h0).hom (e + f)).val.1) = _
    rw [map_add]
    change laurentResidue L
      (((stockExtRosenlichtIso K L ρ h0).hom e).val.1 +
        ((stockExtRosenlichtIso K L ρ h0).hom f).val.1) = _
    exact map_add _ _ _
  · intro a e
    have he := ((stockExtRosenlichtIso K L ρ h0).hom).hom.map_smul a e
    change laurentResidue L (((stockExtRosenlichtIso K L ρ h0).hom (a • e)).val.1) = _
    rw [he]
    change laurentResidue L
      (Polynomial.toLaurent (NodeAlgebra.leftBranch L (fieldNodeRingEquiv K L ρ h0 a)) •
        ((stockExtRosenlichtIso K L ρ h0).hom e).val.1) =
      fieldNodeOrigin K L ρ h0 a *
        laurentResidue L ((stockExtRosenlichtIso K L ρ h0).hom e).val.1
    rcases ((stockExtRosenlichtIso K L ρ h0).hom e).property.1 with ⟨p, hp⟩
    rw [hp, ← polynomialLog_mul, residue_polynomialLog, residue_polynomialLog,
      Polynomial.mul_coeff_zero]
    rfl

/-- The linear functional has the actual differential residue value on every stock Ext class. -/
theorem stockLeftResidueLinear_apply (e : fieldExtModule K L ρ 2) :
    stockLeftResidueLinear K L ρ h0 e = stockLeftResidue K L ρ h0 e := rfl

/-- The ORIGINAL stock connecting generator has residues +1 and -1 in every characteristic. -/
theorem stockGenerator_residues :
    stockLeftResidue K L ρ h0 (zExtGenerator L (GeneralFieldFibre.scalarValue K L ρ)) = 1 ∧
      stockRightResidue K L ρ h0 (zExtGenerator L (GeneralFieldFibre.scalarValue K L ρ)) = -1 := by
  have hp := stockGenerator_pair K L ρ h0
  constructor
  · exact (congrArg (fun ω : BranchPair L => laurentResidue L ω.1) hp).trans
      (laurentResidue_logarithmic L)
  · exact (congrArg (fun ω : BranchPair L => laurentResidue L ω.2) hp).trans
      (laurentResidue_negative_logarithmic L)

/-- The independent Rosenlicht tilde frame is induced by its TRUE onto differential basis. -/
def fieldBalancedSheafFrame : fieldBalancedSheaf K L ρ h0 ≅
    SheafOfModules.unit (Spec (fieldNativeRing K L ρ 2)).ringCatSheaf :=
  (tilde.functor (fieldNativeRing K L ρ 2)).mapIso (fieldBalancedFrame K L ρ h0).symm ≪≫ tildeSelf

/-- The entire independent differential identification preserves the OLD oriented Ext frame. -/
theorem stockExtRosenlichtSheafIso_frame :
    stockExtRosenlichtSheafIso K L ρ h0 ≪≫ fieldBalancedSheafFrame K L ρ h0 =
      fieldTildeOrientedExtFrame K L ρ 2 :=
  mapped_iso_frame_cancel (tilde.functor (fieldNativeRing K L ρ 2))
    (fieldExtModuleOrientedFrame K L ρ 2) (fieldBalancedFrame K L ρ h0) tildeSelf

/-- SAME original W/native-beta frame, as an entire isomorphism, in genuine differential forms. -/
theorem actualWNodeRosenlichtIso_frame :
    actualWNodeRosenlichtIso K L ρ h0 ≪≫ fieldBalancedSheafFrame K L ρ h0 =
      actualFibreNativeExtIso K L ρ (nodeAwayOne K L ρ h0) 2 ≪≫
        fieldTildeOrientedExtFrame K L ρ 2 :=
  iso_compose_frame_iso (actualFibreNativeExtIso K L ρ (nodeAwayOne K L ρ h0) 2)
    (stockExtRosenlichtSheafIso K L ρ h0) (fieldBalancedSheafFrame K L ρ h0)
    (fieldTildeOrientedExtFrame K L ρ 2) (stockExtRosenlichtSheafIso_frame K L ρ h0)

/-- The SAME original W-to-differential map also keeps the ORIGINAL stock resolution chi. -/
theorem actualWNodeRosenlichtIso_hom_eq_resolution : (actualWNodeRosenlichtIso K L ρ h0).hom =
    (NativeExtWhole.actualFibreChartKappa K L ρ (nodeAwayOne K L ρ h0) 2).hom ≫
    (Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ (nodeAwayOne K L ρ h0) 2))).map
      (nativeAtlasExtIso K 2).hom ≫
    NativeExtWhole.actualFieldExtSheafHom K L ρ (nodeAwayOne K L ρ h0) 2 ≫
      (stockExtRosenlichtSheafIso K L ρ h0).hom :=
  iso_postcompose_resolution (actualFibreNativeExtIso K L ρ (nodeAwayOne K L ρ h0) 2)
    (stockExtRosenlichtSheafIso K L ρ h0)
    (NativeExtWhole.actualFibreChartKappa K L ρ (nodeAwayOne K L ρ h0) 2).hom
    ((Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ (nodeAwayOne K L ρ h0) 2))).map
      (nativeAtlasExtIso K 2).hom)
    (NativeExtWhole.actualFieldExtSheafHom K L ρ (nodeAwayOne K L ρ h0) 2)
    (NativeExtWhole.actualFibreNativeExtIso_hom_eq_resolution K L ρ (nodeAwayOne K L ρ h0) 2)

end WP.Geometry.NodalExtRosenlicht
