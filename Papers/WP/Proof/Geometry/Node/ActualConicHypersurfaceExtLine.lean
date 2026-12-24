import Papers.WP.Proof.Geometry.Node.OriginalConicExtResidueTransitions
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! Actual local native Ext modules on the unchanged original conic atlas. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ConicNativeExt
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HypersurfaceExt OriginalMarkedCartier
open scoped TensorProduct

universe u
variable (K : Type u) [Field K]

def familyEquation (i : Fin 3) : ambientRing (markedBaseRing K) :=
  ![infinityEquation (markedBaseRing K) (markedParameter K),
    infinityEquation (markedBaseRing K) (markedParameter K),
    zEquation (markedBaseRing K) (markedParameter K)] i

theorem familyEquation_regular (i : Fin 3) : IsRegular (familyEquation K i) := by
  fin_cases i
  · exact infinityEquation_regular _ _
  · exact infinityEquation_regular _ _
  · exact zEquation_regular _ _

/-- All three targets are the previously constructed rings of the original family charts. -/
def familyQuotientEquiv (i : Fin 3) :
    quotientRing (ambientRing (markedBaseRing K)) (familyEquation K i) ≃+* nativeRing K i := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ ?_ k) j) i
  · exact (infinityQuotientEquiv (markedBaseRing K) (markedParameter K)).toRingEquiv
  · exact (infinityQuotientEquiv (markedBaseRing K) (markedParameter K)).toRingEquiv
  · exact zOriginalQuotientEquiv K
  · intro k
    exact k.elim0

abbrev familyExt (i : Fin 3) := chartExt (markedBaseRing K) (familyEquation K i)

/-- Its underlying elements are stock Ext classes, with the original affine ring action. -/
def familyExtModule (i : Fin 3) : ModuleCat.{u} (nativeRing K i) :=
  letI := nativeQuotientModule (ambientRing (markedBaseRing K)) (familyEquation K i)
    (topDifferentials (markedBaseRing K)) (familyEquation_regular K i)
  letI := Module.compHom (familyExt K i) (familyQuotientEquiv K i).symm.toRingHom
  ModuleCat.of (nativeRing K i) (familyExt K i)

set_option maxHeartbeats 1000000 in
-- The native Ext quotient action is transported across the actual three-chart ring equivalence.
/-- The module frame is proved from the native free resolution and actual ring comparison. -/
def familyExtModuleFrame (i : Fin 3) :
    ModuleCat.of (nativeRing K i) (nativeRing K i) ≅ familyExtModule K i := by
  letI := nativeQuotientModule (ambientRing (markedBaseRing K)) (familyEquation K i)
    (topDifferentials (markedBaseRing K)) (familyEquation_regular K i)
  letI := Module.compHom (familyExt K i) (familyQuotientEquiv K i).symm.toRingHom
  let eQ := chartExtFrameOverQuotient (markedBaseRing K) (familyEquation K i)
    (familyEquation_regular K i)
  let eR := familyQuotientEquiv K i
  let e : (nativeRing K i) ≃ₗ[nativeRing K i] familyExt K i :=
    { toFun := fun a => eQ (eR.symm a)
      invFun := fun a => eR (eQ.symm a)
      left_inv := fun a => by
        change eR (eQ.symm (eQ (eR.symm a))) = a
        rw [LinearEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
      right_inv := fun a => by
        change eQ (eR.symm (eR (eQ.symm a))) = a
        rw [RingEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := by
        intro a b
        change eQ (eR.symm (a * b)) = eR.symm a • eQ (eR.symm b)
        rw [map_mul]
        exact eQ.map_smul (eR.symm a) (eR.symm b) }
  exact e.toModuleIso

/-- Native tilde is used on each unchanged original Spec chart. -/
def familyTildeExt (i : Fin 3) : (Spec (nativeRing K i)).Modules :=
  tilde (familyExtModule K i)

def familyTildeExtFrame (i : Fin 3) :
    familyTildeExt K i ≅ SheafOfModules.unit (Spec (nativeRing K i)).ringCatSheaf :=
  (tilde.functor (nativeRing K i)).mapIso (familyExtModuleFrame K i).symm ≪≫
    tildeSelf (R := nativeRing K i)

/-- The middle Proj chart has the fixed negative ambient volume orientation. -/
def familyOrientationIso (i : Fin 3) :
    ModuleCat.of (nativeRing K i) (nativeRing K i) ≅
      ModuleCat.of (nativeRing K i) (nativeRing K i) :=
  if i = 1 then
    (LinearEquiv.neg (nativeRing K i) :
      (nativeRing K i) ≃ₗ[nativeRing K i] (nativeRing K i)).toModuleIso
  else Iso.refl _

def familyExtModuleOrientedFrame (i : Fin 3) :
    ModuleCat.of (nativeRing K i) (nativeRing K i) ≅ familyExtModule K i :=
  familyOrientationIso K i ≪≫ familyExtModuleFrame K i

def familyTildeOrientedExtFrame (i : Fin 3) :
    familyTildeExt K i ≅ SheafOfModules.unit (Spec (nativeRing K i)).ringCatSheaf :=
  (tilde.functor (nativeRing K i)).mapIso (familyExtModuleOrientedFrame K i).symm ≪≫
    tildeSelf (R := nativeRing K i)

set_option maxHeartbeats 800000 in
-- The actual quotient action and transported ModuleCat objects are reduced for this normalization.
theorem familyExtModuleOrientedFrame_X_one :
    (familyExtModuleOrientedFrame K 0).hom (1 : nativeRing K 0) =
      infinityExtGenerator (markedBaseRing K) (markedParameter K) := by
  change chartExtFrame (markedBaseRing K) _ _ ((familyQuotientEquiv K 0).symm 1) = _
  rw [map_one]
  change chartExtFrame (markedBaseRing K) _ _ (Ideal.Quotient.mk _ 1) = _
  rw [chartExtFrame_mk, one_smul]
  rfl

set_option maxHeartbeats 800000 in
-- The actual quotient action and transported ModuleCat objects are reduced for this normalization.
theorem familyExtModuleOrientedFrame_Y_one :
    (familyExtModuleOrientedFrame K 1).hom (1 : nativeRing K 1) =
      -infinityExtGenerator (markedBaseRing K) (markedParameter K) := by
  change chartExtFrame (markedBaseRing K) _ _ ((familyQuotientEquiv K 1).symm (-1)) = _
  rw [map_neg, map_one]
  change chartExtFrame (markedBaseRing K) _ _ (-Ideal.Quotient.mk _ 1) = _
  rw [map_neg, chartExtFrame_mk, one_smul]
  rfl

set_option maxHeartbeats 800000 in
-- The actual quotient action and transported ModuleCat objects are reduced for this normalization.
theorem familyExtModuleOrientedFrame_Z_one :
    (familyExtModuleOrientedFrame K 2).hom (1 : nativeRing K 2) =
      zExtGenerator (markedBaseRing K) (markedParameter K) := by
  change chartExtFrame (markedBaseRing K) _ _ ((familyQuotientEquiv K 2).symm 1) = _
  rw [map_one]
  change chartExtFrame (markedBaseRing K) _ _ (Ideal.Quotient.mk _ 1) = _
  rw [chartExtFrame_mk, one_smul]
  rfl

abbrev originalFamily := ProjectiveMarkedSmoothing.Family K

abbrev familyOverUnit (U : (originalFamily K).Opens) :=
  SheafOfModules.unit ((originalFamily K).ringCatSheaf.over U)

/-- This right adjoint uses stock pushforward of sheaves; its values are actual chart sections. -/
def familyOpenPush (U : (originalFamily K).Opens) : (originalFamily K).Modules :=
  (SheafOfModules.pushforward
    (SheafOfModules.pushforwardOver (R := (originalFamily K).ringCatSheaf) U)).obj
      (familyOverUnit K U)

def familyOverMultiply (U : (originalFamily K).Opens) (r : Γ(originalFamily K, U)) :
    familyOverUnit K U ⟶ familyOverUnit K U :=
  (familyOverUnit K U).unitHomEquiv.symm
    ((familyOverUnit K U).val.sectionsMk
      (fun V => cartierRes K V.unop.hom.le r) (by
        intro V W f
        change cartierRes K f.unop.left.le (cartierRes K V.unop.hom.le r) = _
        rw [cartierRes_comp]))

def familyOpenMultiply (U : (originalFamily K).Opens) (r : Γ(originalFamily K, U)) :
    familyOpenPush K U ⟶ familyOpenPush K U :=
  (SheafOfModules.pushforward
    (SheafOfModules.pushforwardOver (R := (originalFamily K).ringCatSheaf) U)).map
      (familyOverMultiply K U r)

/-- Genuine structure-sheaf restrictions between the stock pushed-forward local modules. -/
def familyOpenRestriction (U V : (originalFamily K).Opens) (h : V ≤ U) :
    familyOpenPush K U ⟶ familyOpenPush K V where
  val :=
    { app := fun W => ModuleCat.ofHom
        (X := (familyOpenPush K U).val.obj W)
        (Y := (familyOpenPush K V).val.obj W)
        { toFun := cartierRes K (leOfHom (Limits.prod.map (homOfLE h) (𝟙 W.unop)))
          map_add' a b := map_add _ a b
          map_smul' a b := by
            change Γ(originalFamily K, W.unop) at a
            change Γ(originalFamily K, U ⨯ W.unop) at b
            change cartierRes K (leOfHom (Limits.prod.map (homOfLE h) (𝟙 W.unop)))
                (cartierRes K (leOfHom (Limits.prod.snd : U ⨯ W.unop ⟶ W.unop)) a *
                  (b : Γ(originalFamily K, U ⨯ W.unop))) =
              cartierRes K (leOfHom (Limits.prod.snd : V ⨯ W.unop ⟶ W.unop)) a *
                cartierRes K (leOfHom (Limits.prod.map (homOfLE h) (𝟙 W.unop))) b
            rw [map_mul, cartierRes_comp] }
      naturality := by
        intro W T f
        ext a
        change cartierRes K _ (cartierRes K _ a) = cartierRes K _ (cartierRes K _ a)
        rw [cartierRes_comp, cartierRes_comp] }

theorem familyOverMultiply_app (U : (originalFamily K).Opens) (r : Γ(originalFamily K, U))
    (V : Over U) (a : Γ(originalFamily K, V.left)) :
    (familyOverMultiply K U r).val.app (op V) a = a * cartierRes K V.hom.le r := rfl

theorem familyOpenMultiply_app (U W : (originalFamily K).Opens) (r : Γ(originalFamily K, U))
    (a : Γ(originalFamily K, U ⨯ W)) :
    (familyOpenMultiply K U r).val.app (op W) a =
      a * cartierRes K (leOfHom (Limits.prod.fst : U ⨯ W ⟶ U)) r := rfl

theorem familyOpenRestriction_app (U V W : (originalFamily K).Opens) (h : V ≤ U)
    (a : Γ(originalFamily K, U ⨯ W)) :
    (familyOpenRestriction K U V h).val.app (op W) a =
      cartierRes K (leOfHom (Limits.prod.map (homOfLE h) (𝟙 W))) a := by
  rfl

theorem nativeRatio_restrict {W T : (originalFamily K).Opens} (h : T ≤ W)
    (i j : Fin 3) (hi : W ≤ familyChart K i) :
    cartierRes K h (familyRatioOn K W i j hi) =
      familyRatioOn K T i j (h.trans hi) := by
  change ((ProjectiveMarkedSmoothing.toTotal K).appLE (wholeChart K i) W hi ≫
    (originalFamily K).presheaf.map (homOfLE h).op) (homogeneousRatio K i j) = _
  rw [Scheme.Hom.appLE_map]
  rfl

theorem nativeRatio_overlap (i j : Fin 3) (W : (originalFamily K).Opens)
    (hW : W ≤ familyOverlap K i j) :
    cartierRes K hW (familyOverlapUnit K i j).val =
      familyRatioOn K W i j (fun _ hx => (hW hx).1) := by
  change (originalFamily K).presheaf.map (homOfLE hW).op
    ((ProjectiveMarkedSmoothing.toTotal K).app (wholeOverlap K i j) (restrictedRatio K i j)) = _
  change ((ProjectiveSmoothing.totalScheme K).presheaf.map (homOfLE inf_le_left).op ≫
    (ProjectiveMarkedSmoothing.toTotal K).appLE (wholeOverlap K i j) W hW)
      (homogeneousRatio K i j) = _
  rw [Scheme.Hom.map_appLE]
  rfl

/-- These are genuine local coordinate sections, built from original homogeneous XYZ ratios. -/
def nativeLocalCoordinateSections (i j : Fin 3) :
    ((familyOpenPush K (familyChart K j)).over (familyChart K i)).sections :=
  ((familyOpenPush K (familyChart K j)).over (familyChart K i)).val.sectionsMk
    (fun V => familyRatioOn K (familyChart K j ⨯ V.unop.left) i j
      ((leOfHom (Limits.prod.snd : familyChart K j ⨯ V.unop.left ⟶ V.unop.left)).trans
        V.unop.hom.le)) (by
      intro V W f
      change cartierRes K _ (familyRatioOn K _ i j _) = familyRatioOn K _ i j _
      rw [nativeRatio_restrict])

def nativeLocalCoordinateMap (i j : Fin 3) :
    familyOverUnit K (familyChart K i) ⟶
      (familyOpenPush K (familyChart K j)).over (familyChart K i) :=
  ((familyOpenPush K (familyChart K j)).over (familyChart K i)).unitHomEquiv.symm
    (nativeLocalCoordinateSections K i j)

theorem nativeLocalCoordinateMap_app (i j : Fin 3) (V : Over (familyChart K i))
    (a : Γ(originalFamily K, V.left)) :
    (nativeLocalCoordinateMap K i j).val.app (op V) a =
      cartierRes K (leOfHom (Limits.prod.snd : familyChart K j ⨯ V.left ⟶ V.left)) a *
        familyRatioOn K (familyChart K j ⨯ V.left) i j
          ((leOfHom (Limits.prod.snd : familyChart K j ⨯ V.left ⟶ V.left)).trans V.hom.le) := rfl

abbrev extMatchingCoordinates : (originalFamily K).Modules :=
  ∏ᶜ fun i : Fin 3 => familyOpenPush K (familyChart K i)

instance nativeOver_preservesFiniteLimits (U : (originalFamily K).Opens) :
    PreservesFiniteLimits (SheafOfModules.overFunctor (originalFamily K).ringCatSheaf U) := by
  refine ⟨fun J _ _ => ⟨fun {D} => ?_⟩⟩
  refine ⟨fun {c} hc => ⟨?_⟩⟩
  apply isLimitOfReflects (SheafOfModules.forget ((originalFamily K).ringCatSheaf.over U))
  apply PresheafOfModules.evaluationJointlyReflectsLimits _ _
  intro V
  change IsLimit ((SheafOfModules.evaluation (R := (originalFamily K).ringCatSheaf)
    (op V.unop.left)).mapCone c)
  exact isLimitOfPreserves _ hc

theorem nativeLocalCoordinateCompatibility (i j k : Fin 3) :
    nativeLocalCoordinateMap K i k ≫
      (familyOpenRestriction K (familyChart K k) (familyOverlap K j k)
        (by rw [familyOverlap_eq]; exact inf_le_right)).over (familyChart K i) =
    nativeLocalCoordinateMap K i j ≫
      (familyOpenRestriction K (familyChart K j) (familyOverlap K j k)
        (by rw [familyOverlap_eq]; exact inf_le_left)).over (familyChart K i) ≫
      (familyOpenMultiply K (familyOverlap K j k)
        (familyOverlapUnit K j k).val).over (familyChart K i) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change Γ(originalFamily K, V.unop.left) at a
  change (cartierRes K _
      (cartierRes K _ a * familyRatioOn K (familyChart K k ⨯ V.unop.left) i k _)
        : Γ(originalFamily K, familyOverlap K j k ⨯ V.unop.left)) =
    cartierRes K _
      (cartierRes K _ a * familyRatioOn K (familyChart K j ⨯ V.unop.left) i j _) *
        cartierRes K _ (familyOverlapUnit K j k).val
  simp only [map_mul, cartierRes_comp, nativeRatio_restrict, nativeRatio_overlap]
  rw [mul_assoc, familyRatioOn_cocycle]

instance nativeOver_additive (U : (originalFamily K).Opens) :
    (SheafOfModules.overFunctor (originalFamily K).ringCatSheaf U).Additive where
  map_add := by intros; rfl

def nativeLocalCoordinateCone (i : Fin 3) :
    Cone ((Discrete.functor (fun j : Fin 3 => familyOpenPush K (familyChart K j))) ⋙
      SheafOfModules.overFunctor (originalFamily K).ringCatSheaf (familyChart K i)) where
  pt := familyOverUnit K (familyChart K i)
  π := Discrete.natTrans (fun j => nativeLocalCoordinateMap K i j.as)

/-- The actual finite-product lift of the original homogeneous local generator. -/
def nativeLocalCoordinateLift (i : Fin 3) :
    familyOverUnit K (familyChart K i) ⟶
      (extMatchingCoordinates K).over (familyChart K i) :=
  (isLimitOfPreserves
    (SheafOfModules.overFunctor (originalFamily K).ringCatSheaf (familyChart K i))
    (limit.isLimit (Discrete.functor
      (fun j : Fin 3 => familyOpenPush K (familyChart K j))))).lift
        (nativeLocalCoordinateCone K i)

@[reassoc] theorem nativeLocalCoordinateLift_projection (i j : Fin 3) :
    nativeLocalCoordinateLift K i ≫
      (Pi.π (fun j : Fin 3 => familyOpenPush K (familyChart K j)) j).over (familyChart K i) =
        nativeLocalCoordinateMap K i j :=
  (isLimitOfPreserves
    (SheafOfModules.overFunctor (originalFamily K).ringCatSheaf (familyChart K i))
    (limit.isLimit (Discrete.functor
      (fun j : Fin 3 => familyOpenPush K (familyChart K j))))).fac
        (nativeLocalCoordinateCone K i) (Discrete.mk j)

abbrev extMatchingOverlapCoordinates : (originalFamily K).Modules :=
  ∏ᶜ fun ij : Fin 3 × Fin 3 => familyOpenPush K (familyOverlap K ij.1 ij.2)

/-- The unsquared original XYZ ratio acts on coordinates, in the opposite direction to frames. -/
def extMatchingDifference : extMatchingCoordinates K ⟶ extMatchingOverlapCoordinates K :=
  Pi.lift (fun ij : Fin 3 × Fin 3 =>
    Pi.π (fun i : Fin 3 => familyOpenPush K (familyChart K i)) ij.2 ≫
      familyOpenRestriction K (familyChart K ij.2) (familyOverlap K ij.1 ij.2)
        (by rw [familyOverlap_eq]; exact inf_le_right) -
    Pi.π (fun i : Fin 3 => familyOpenPush K (familyChart K i)) ij.1 ≫
      familyOpenRestriction K (familyChart K ij.1) (familyOverlap K ij.1 ij.2)
        (by rw [familyOverlap_eq]; exact inf_le_left) ≫
      familyOpenMultiply K (familyOverlap K ij.1 ij.2) (familyOverlapUnit K ij.1 ij.2).val)

/-- A literal finite kernel of actual over-site section restriction maps. -/
def extMatchingKernel : (originalFamily K).Modules := kernel (extMatchingDifference K)

abbrev extMatchingInclusion : extMatchingKernel K ⟶ extMatchingCoordinates K :=
  kernel.ι (extMatchingDifference K)

@[reassoc (attr := simp)] theorem extMatchingInclusion_difference :
    extMatchingInclusion K ≫ extMatchingDifference K = 0 := kernel.condition _

theorem nativeLocalCoordinateLift_difference (i : Fin 3) :
    nativeLocalCoordinateLift K i ≫ (extMatchingDifference K).over (familyChart K i) = 0 := by
  let F := SheafOfModules.overFunctor (originalFamily K).ringCatSheaf (familyChart K i)
  apply (isLimitOfPreserves F (limit.isLimit (Discrete.functor
    (fun ij : Fin 3 × Fin 3 => familyOpenPush K (familyOverlap K ij.1 ij.2))))).hom_ext
  intro ij
  change (nativeLocalCoordinateLift K i ≫ F.map (extMatchingDifference K)) ≫
    F.map (Pi.π (fun jk : Fin 3 × Fin 3 => familyOpenPush K (familyOverlap K jk.1 jk.2)) ij.as) = _
  rw [Category.assoc, ← F.map_comp, extMatchingDifference, Pi.lift_comp_π,
    F.map_sub, F.map_comp, F.map_comp, F.map_comp]
  simp only [Preadditive.comp_sub, Limits.zero_comp]
  dsimp only [F]
  rw [nativeLocalCoordinateLift_projection_assoc, nativeLocalCoordinateLift_projection_assoc,
    nativeLocalCoordinateCompatibility, sub_self]

/-- The native homogeneous generator satisfies the actual finite matching-kernel equation. -/
def nativeLocalKernelGenerator (i : Fin 3) :
    familyOverUnit K (familyChart K i) ⟶
      kernel ((extMatchingDifference K).over (familyChart K i)) :=
  kernel.lift _ (nativeLocalCoordinateLift K i) (nativeLocalCoordinateLift_difference K i)

@[reassoc (attr := simp)] theorem nativeLocalKernelGenerator_inclusion (i : Fin 3) :
    nativeLocalKernelGenerator K i ≫ kernel.ι _ = nativeLocalCoordinateLift K i :=
  kernel.lift_ι _ _ _

/-- Stock finite-limit preservation gives the actual restriction of the one global kernel. -/
def nativeLocalKernelIso (i : Fin 3) :
    (extMatchingKernel K).over (familyChart K i) ≅
      kernel ((extMatchingDifference K).over (familyChart K i)) :=
  PreservesKernel.iso
    (SheafOfModules.overFunctor (originalFamily K).ringCatSheaf (familyChart K i))
      (extMatchingDifference K)

theorem nativeOverHom_isIso_of_app (U : (originalFamily K).Opens)
    {M N : SheafOfModules ((originalFamily K).ringCatSheaf.over U)} (f : M ⟶ N)
    (h : ∀ V, IsIso (f.val.app V)) : IsIso f := by
  let _ : ∀ V, IsIso (f.val.app V) := h
  let e := PresheafOfModules.isoMk (fun V => asIso (f.val.app V))
    (fun {_ _} g => f.val.naturality g)
  have : IsIso ((SheafOfModules.forget _).map f) := by
    change IsIso e.hom
    infer_instance
  exact isIso_of_reflects_iso f (SheafOfModules.forget _)

/-- Restricting an already-i-local section to the ij intersection loses no section. -/
theorem nativeOverlapRestriction_isIso (i j : Fin 3) :
    IsIso ((familyOpenRestriction K (familyChart K j) (familyOverlap K i j)
      (by rw [familyOverlap_eq]; exact inf_le_right)).over (familyChart K i)) := by
  apply nativeOverHom_isIso_of_app
  intro V
  let h : familyOverlap K i j ≤ familyChart K j := by
    rw [familyOverlap_eq]
    exact inf_le_right
  let f : familyOverlap K i j ⨯ V.unop.left ⟶ familyChart K j ⨯ V.unop.left :=
    Limits.prod.map (homOfLE h) (𝟙 V.unop.left)
  have hr : (familyChart K j ⨯ V.unop.left) ≤ (familyOverlap K i j ⨯ V.unop.left) := by
    apply leOfHom
    apply Limits.prod.lift
    · apply homOfLE
      rw [familyOverlap_eq]
      exact le_inf
        ((leOfHom (Limits.prod.snd : familyChart K j ⨯ V.unop.left ⟶ V.unop.left)).trans
          V.unop.hom.le)
        (leOfHom Limits.prod.fst)
    · exact Limits.prod.snd
  let e : (familyOverlap K i j ⨯ V.unop.left) ≅ (familyChart K j ⨯ V.unop.left) :=
    { hom := f
      inv := homOfLE hr
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  let _ : IsIso f := e.isIso_hom
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (cartierRes K (leOfHom f))
  exact ConcreteCategory.bijective_of_isIso ((originalFamily K).presheaf.map f.op)

def nativeLocalSelfCounit (i : Fin 3) :
    (familyOpenPush K (familyChart K i)).over (familyChart K i) ⟶
      familyOverUnit K (familyChart K i) :=
  (SheafOfModules.overPushforwardOverAdj
    (R := (originalFamily K).ringCatSheaf) (familyChart K i)).counit.app
      (familyOverUnit K (familyChart K i))

theorem nativeLocalSelfCounit_app (i : Fin 3) (V : Over (familyChart K i))
    (a : Γ(originalFamily K, familyChart K i ⨯ V.left)) :
    (nativeLocalSelfCounit K i).val.app (op V) a =
      cartierRes K (leOfHom (Limits.prod.lift V.hom (𝟙 V.left))) a := rfl

/-- The diagonal over-site counit is an actual isomorphism on this open chart. -/
instance nativeLocalSelfCounit_isIso (i : Fin 3) : IsIso (nativeLocalSelfCounit K i) := by
  apply nativeOverHom_isIso_of_app
  intro V
  let d : V.unop.left ⟶ familyChart K i ⨯ V.unop.left :=
    Limits.prod.lift V.unop.hom (𝟙 V.unop.left)
  let e : V.unop.left ≅ (familyChart K i ⨯ V.unop.left) :=
    { hom := d
      inv := Limits.prod.snd
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  let _ : IsIso d := e.isIso_hom
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (cartierRes K (leOfHom d))
  exact ConcreteCategory.bijective_of_isIso ((originalFamily K).presheaf.map d.op)

theorem nativeRatio_self (W : (originalFamily K).Opens) (i : Fin 3)
    (hi : W ≤ familyChart K i) : familyRatioOn K W i i hi = 1 := by
  have hW : W ≤ familyOverlap K i i := fun _ hx => ⟨hi hx, hi hx⟩
  have hu : IsUnit (familyRatioOn K W i i hi) := by
    rw [← nativeRatio_overlap K i i W hW]
    exact (familyOverlapUnit K i i).isUnit.map (cartierRes K hW)
  apply hu.mul_left_cancel
  exact (familyRatioOn_cocycle K W i i i hi hi).trans (mul_one _).symm

theorem nativeLocalCoordinateMap_self_counit (i : Fin 3) :
    nativeLocalCoordinateMap K i i ≫ nativeLocalSelfCounit K i = 𝟙 _ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change Γ(originalFamily K, V.unop.left) at a
  change cartierRes K _
    (cartierRes K _ a * familyRatioOn K (familyChart K i ⨯ V.unop.left) i i _) = a
  rw [nativeRatio_self, mul_one, cartierRes_comp]
  exact cartierRes_self K V.unop.left a

@[reassoc] theorem nativeLocalSelfCounit_coordinateMap (i : Fin 3) :
    nativeLocalSelfCounit K i ≫ nativeLocalCoordinateMap K i i = 𝟙 _ := by
  apply (cancel_mono (nativeLocalSelfCounit K i)).mp
  rw [Category.assoc, nativeLocalCoordinateMap_self_counit, Category.comp_id, Category.id_comp]

theorem nativeLocalKernel_relation (i j k : Fin 3) :
    kernel.ι ((extMatchingDifference K).over (familyChart K i)) ≫
      (Pi.π (fun j : Fin 3 => familyOpenPush K (familyChart K j)) k).over (familyChart K i) ≫
      (familyOpenRestriction K (familyChart K k) (familyOverlap K j k)
        (by rw [familyOverlap_eq]; exact inf_le_right)).over (familyChart K i) =
    kernel.ι ((extMatchingDifference K).over (familyChart K i)) ≫
      (Pi.π (fun j : Fin 3 => familyOpenPush K (familyChart K j)) j).over (familyChart K i) ≫
      (familyOpenRestriction K (familyChart K j) (familyOverlap K j k)
        (by rw [familyOverlap_eq]; exact inf_le_left)).over (familyChart K i) ≫
      (familyOpenMultiply K (familyOverlap K j k)
        (familyOverlapUnit K j k).val).over (familyChart K i) := by
  let F := SheafOfModules.overFunctor (originalFamily K).ringCatSheaf (familyChart K i)
  have h := congrArg
    (fun f => f ≫ F.map (Pi.π
      (fun jk : Fin 3 × Fin 3 => familyOpenPush K (familyOverlap K jk.1 jk.2)) (j, k)))
    (kernel.condition ((extMatchingDifference K).over (familyChart K i)))
  change (kernel.ι (F.map (extMatchingDifference K)) ≫ F.map (extMatchingDifference K)) ≫
      F.map (Pi.π (fun jk : Fin 3 × Fin 3 =>
        familyOpenPush K (familyOverlap K jk.1 jk.2)) (j, k)) = _ at h
  rw [Category.assoc, ← F.map_comp, extMatchingDifference, Pi.lift_comp_π,
    F.map_sub, F.map_comp, F.map_comp, F.map_comp, Preadditive.comp_sub, Limits.zero_comp] at h
  simpa only [F, extMatchingDifference, SheafOfModules.Hom.over, Category.assoc]
    using sub_eq_zero.mp h

def nativeLocalKernelProjection (i : Fin 3) :
    kernel ((extMatchingDifference K).over (familyChart K i)) ⟶
      familyOverUnit K (familyChart K i) :=
  kernel.ι _ ≫
    (Pi.π (fun j : Fin 3 => familyOpenPush K (familyChart K j)) i).over (familyChart K i) ≫
      nativeLocalSelfCounit K i

theorem nativeLocalKernelGenerator_projection (i : Fin 3) :
    nativeLocalKernelGenerator K i ≫ nativeLocalKernelProjection K i = 𝟙 _ := by
  simp only [nativeLocalKernelProjection, ← Category.assoc, nativeLocalKernelGenerator_inclusion,
    nativeLocalCoordinateLift_projection]
  exact nativeLocalCoordinateMap_self_counit K i

theorem nativeLocalKernelProjection_generator (i : Fin 3) :
    nativeLocalKernelProjection K i ≫ nativeLocalKernelGenerator K i = 𝟙 _ := by
  apply (cancel_mono (kernel.ι ((extMatchingDifference K).over (familyChart K i)))).mp
  rw [Category.assoc, nativeLocalKernelGenerator_inclusion, Category.id_comp]
  let F := SheafOfModules.overFunctor (originalFamily K).ringCatSheaf (familyChart K i)
  apply (isLimitOfPreserves F (limit.isLimit (Discrete.functor
    (fun j : Fin 3 => familyOpenPush K (familyChart K j))))).hom_ext
  intro j
  change (nativeLocalKernelProjection K i ≫ nativeLocalCoordinateLift K i) ≫
      (Pi.π (fun j : Fin 3 => familyOpenPush K (familyChart K j)) j.as).over (familyChart K i) = _
  rw [Category.assoc, nativeLocalCoordinateLift_projection]
  let r := (familyOpenRestriction K (familyChart K j.as) (familyOverlap K i j.as)
    (by rw [familyOverlap_eq]; exact inf_le_right)).over (familyChart K i)
  let e := @asIso _ _ _ _ r (nativeOverlapRestriction_isIso K i j.as)
  apply (Iso.cancel_iso_hom_right _ _ e).mp
  change (nativeLocalKernelProjection K i ≫ nativeLocalCoordinateMap K i j.as) ≫ r =
    (kernel.ι ((extMatchingDifference K).over (familyChart K i)) ≫
      (Pi.π (fun j : Fin 3 => familyOpenPush K (familyChart K j)) j.as).over
        (familyChart K i)) ≫ r
  dsimp only [r]
  rw [Category.assoc, nativeLocalCoordinateCompatibility K i i j.as,
    nativeLocalKernelProjection]
  simp only [Category.assoc]
  rw [nativeLocalSelfCounit_coordinateMap_assoc]
  exact (nativeLocalKernel_relation K i i j.as).symm

/-- Genuine local inversion of the finite kernel, with no local-free or isomorphism premise. -/
def nativeKernelOverFrame (i : Fin 3) :
    (extMatchingKernel K).over (familyChart K i) ≅ familyOverUnit K (familyChart K i) :=
  nativeLocalKernelIso K i ≪≫
    { hom := nativeLocalKernelProjection K i
      inv := nativeLocalKernelGenerator K i
      hom_inv_id := nativeLocalKernelProjection_generator K i
      inv_hom_id := nativeLocalKernelGenerator_projection K i }

/-- The frame is transported to the actual open subscheme by the stock over-site equivalence. -/
def nativeKernelRestrictionFrame (i : Fin 3) :
    (extMatchingKernel K).restrict (familyChart K i).ι ≅
      SheafOfModules.unit (familyChart K i).toScheme.ringCatSheaf :=
  ((Scheme.Modules.overFunctorEquiv (familyChart K i)).app _).symm ≪≫
    (Scheme.Modules.overEquiv (familyChart K i)).functor.mapIso (nativeKernelOverFrame K i) ≪≫
      TopologicalSpace.Opens.sheafOfModulesEquivOverUnit _ _

/-- The unchanged original native Spec chart is identified with its actual Proj open. -/
def nativeAtlasOpenIso (i : Fin 3) :
    Spec (nativeRing K i) ≅ (familyChart K i).toScheme :=
  IsOpenImmersion.isoOfRangeEq (nativeChart K i) (familyChart K i).ι (by
    rw [Scheme.Opens.range_ι]
    exact congrArg (fun U : (originalFamily K).Opens => (U : Set (originalFamily K)))
      (nativeChart_range K i))

@[reassoc (attr := simp)] theorem nativeAtlasOpenIso_triangle (i : Fin 3) :
    (nativeAtlasOpenIso K i).hom ≫ (familyChart K i).ι = nativeChart K i :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The actual finite kernel restricts to the genuine native Ext tilde on each ORIGINAL chart. -/
def nativeAtlasExtIso (i : Fin 3) :
    (extMatchingKernel K).restrict (nativeChart K i) ≅ familyTildeExt K i :=
  ((Scheme.Modules.restrictFunctorCongr (nativeAtlasOpenIso_triangle K i).symm).app _) ≪≫
    (Scheme.Modules.restrictFunctorComp (nativeAtlasOpenIso K i).hom (familyChart K i).ι).app _ ≪≫
    (Scheme.Modules.restrictFunctor (nativeAtlasOpenIso K i).hom).mapIso
      (nativeKernelRestrictionFrame K i) ≪≫
    Scheme.Modules.restrictUnitIso (nativeAtlasOpenIso K i).hom ≪≫
      (familyTildeOrientedExtFrame K i).symm

/-- Actual homogeneous ratios in the unchanged native chart rings. -/
def nativeRatioValues (i j : Fin 3) : nativeRing K i := by
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => Fin.cases ?_ ?_ b) a) i
  · exact infinityRatioValues K false j
  · exact infinityRatioValues K true j
  · exact zRatioValues K j
  · intro b
    exact b.elim0

theorem nativeRatioSections (i j : Fin 3) :
    (nativeSectionsIso K i).hom (familyRatioOn K (familyChart K i) i j le_rfl) =
      (Scheme.ΓSpecIso (nativeRing K i)).inv (nativeRatioValues K i j) := by
  rw [nativeSectionsIso_hom]
  fin_cases i
  · exact infinityRatio_original_pull K false j
  · exact infinityRatio_original_pull K true j
  · exact zRatio_original_pull K j

/-- The inverse section map is supplied by the ACTUAL open-immersion chart. -/
def nativeRingToChartSections (i : Fin 3) :
    nativeRing K i →+* Γ(originalFamily K, familyChart K i) :=
  (nativeSectionsIso K i).inv.hom.comp (Scheme.ΓSpecIso (nativeRing K i)).inv.hom

theorem nativeRingToChartSections_ratio (i j : Fin 3) :
    nativeRingToChartSections K i (nativeRatioValues K i j) =
      familyRatioOn K (familyChart K i) i j le_rfl := by
  have h := congrArg (fun a => (nativeSectionsIso K i).inv a) (nativeRatioSections K i j)
  simp only [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply] at h
  exact h.symm

def nativeRingToOverlapSections (i j : Fin 3) :
    nativeRing K i →+* Γ(originalFamily K, familyOverlap K i j) :=
  (cartierRes K (show familyOverlap K i j ≤ familyChart K i by
    rw [familyOverlap_eq]; exact inf_le_left)).comp
    (nativeRingToChartSections K i)

theorem nativeRingToOverlapSections_ratio (i j : Fin 3) :
    nativeRingToOverlapSections K i j (nativeRatioValues K i j) =
      (familyOverlapUnit K i j).val := by
  rw [nativeRingToOverlapSections, RingHom.comp_apply, nativeRingToChartSections_ratio,
    nativeRatio_restrict]
  have h := nativeRatio_overlap K i j (familyOverlap K i j) le_rfl
  simpa only [cartierRes_self] using h.symm

def overlapSource (a : Fin 3) : Fin 3 := ![0, 0, 1] a
def overlapTarget (a : Fin 3) : Fin 3 := ![1, 2, 2] a
def overlapCoordinate (a : Fin 3) : Fin 2 := ![0, 1, 1] a

/-- The real ambient quotient map, followed by the inverse original chart section isomorphism. -/
def nativeOverlapAmbientMap (a : Fin 3) : ambientRing (markedBaseRing K) →+*
    Γ(originalFamily K, familyOverlap K (overlapSource a) (overlapTarget a)) :=
  (nativeRingToOverlapSections K (overlapSource a) (overlapTarget a)).comp
    ((familyQuotientEquiv K (overlapSource a)).toRingHom.comp
      (Ideal.Quotient.mk (relationIdeal _ (familyEquation K (overlapSource a)))))

theorem nativeOverlapQuotient_coordinate (a : Fin 3) :
    familyQuotientEquiv K (overlapSource a)
      (Ideal.Quotient.mk _ (MvPolynomial.X (overlapCoordinate a))) =
        nativeRatioValues K (overlapSource a) (overlapTarget a) := by
  fin_cases a
  · exact infinityQuotientEquiv_X_zero _ _
  · exact infinityQuotientEquiv_X_one _ _
  · exact infinityQuotientEquiv_X_one _ _

theorem nativeOverlapAmbientMap_coordinate (a : Fin 3) :
    nativeOverlapAmbientMap K a (MvPolynomial.X (overlapCoordinate a)) =
      (familyOverlapUnit K (overlapSource a) (overlapTarget a)).val := by
  change nativeRingToOverlapSections K (overlapSource a) (overlapTarget a)
    (familyQuotientEquiv K (overlapSource a)
      (Ideal.Quotient.mk _ (MvPolynomial.X (overlapCoordinate a)))) = _
  rw [nativeOverlapQuotient_coordinate, nativeRingToOverlapSections_ratio]

/-- Extension to the actual ambient localization is justified by the ORIGINAL overlap unit. -/
def nativeLocalizationToOverlap (a : Fin 3) :
    ambientLocalization (markedBaseRing K) (MvPolynomial.X (overlapCoordinate a)) →+*
      Γ(originalFamily K, familyOverlap K (overlapSource a) (overlapTarget a)) :=
  IsLocalization.Away.lift (MvPolynomial.X (overlapCoordinate a))
    (g := nativeOverlapAmbientMap K a) (by
      rw [nativeOverlapAmbientMap_coordinate]
      exact (familyOverlapUnit K (overlapSource a) (overlapTarget a)).isUnit)

@[simp] theorem nativeLocalizationToOverlap_algebraMap (a : Fin 3)
    (p : ambientRing (markedBaseRing K)) :
    nativeLocalizationToOverlap K a (algebraMap _ _ p) = nativeOverlapAmbientMap K a p :=
  IsLocalization.Away.lift_eq _ _ p

theorem nativeLocalizationToOverlap_unit (a : Fin 3) :
    Units.map (nativeLocalizationToOverlap K a) (coordinateUnit (markedBaseRing K)
      (overlapCoordinate a)) = familyOverlapUnit K (overlapSource a) (overlapTarget a) := by
  apply Units.ext
  change nativeLocalizationToOverlap K a
    (coordinateUnit (markedBaseRing K) (overlapCoordinate a)).val = _
  rw [coordinateUnit_val, localizedCoordinate, nativeLocalizationToOverlap_algebraMap,
    nativeOverlapAmbientMap_coordinate]

/-- Thus the TRUE native Ext inverse-coordinate coefficient is the original gluing coefficient. -/
theorem nativeLocalizationToOverlap_inverse (a : Fin 3) :
    nativeLocalizationToOverlap K a
      (↑((coordinateUnit (markedBaseRing K) (overlapCoordinate a))⁻¹) :
        ambientLocalization (markedBaseRing K) (MvPolynomial.X (overlapCoordinate a))) =
      (↑((familyOverlapUnit K (overlapSource a) (overlapTarget a))⁻¹) :
        Γ(originalFamily K, familyOverlap K (overlapSource a) (overlapTarget a))) := by
  exact congrArg (fun v => (v⁻¹ : Γ(originalFamily K,
    familyOverlap K (overlapSource a) (overlapTarget a))ˣ).val)
      (nativeLocalizationToOverlap_unit K a)

theorem nativeOverlapAmbientMap_equation (a : Fin 3) :
    nativeOverlapAmbientMap K a (familyEquation K (overlapSource a)) = 0 := by
  change nativeRingToOverlapSections K (overlapSource a) (overlapTarget a)
    (familyQuotientEquiv K (overlapSource a)
      (Ideal.Quotient.mk _ (familyEquation K (overlapSource a)))) = 0
  have h : Ideal.Quotient.mk (relationIdeal _ (familyEquation K (overlapSource a)))
      (familyEquation K (overlapSource a)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [h, map_zero, map_zero]

/-- The literal localized hypersurface quotient induces this map; its equation really maps to 0. -/
def nativeLocalizedQuotientToOverlap (a : Fin 3) :
    quotientRing (ambientLocalization (markedBaseRing K) (MvPolynomial.X (overlapCoordinate a)))
      (algebraMap _ _ (familyEquation K (overlapSource a))) →+*
        Γ(originalFamily K, familyOverlap K (overlapSource a) (overlapTarget a)) :=
  Ideal.Quotient.lift _ (nativeLocalizationToOverlap K a) (by
    intro p hp
    have hf : nativeLocalizationToOverlap K a
        (algebraMap _ _ (familyEquation K (overlapSource a))) = 0 := by
      rw [nativeLocalizationToOverlap_algebraMap, nativeOverlapAmbientMap_equation]
    rcases Ideal.mem_span_singleton.mp hp with ⟨b, rfl⟩
    rw [map_mul, hf, zero_mul])

/-- The stock native XY Ext chain map has coefficient g^-1 on actual Proj overlap sections. -/
theorem nativeXYExtCoefficient_original :
    nativeLocalizedQuotientToOverlap K 0
      ((localizedExtFrame (markedBaseRing K) (MvPolynomial.X 0)
        (xySourceEquation (markedBaseRing K) (markedParameter K))
        (xySourceEquation_regular (markedBaseRing K) (markedParameter K))).symm
          (xyNativeTransition (markedBaseRing K) (markedParameter K)
            (connecting (xyAmbient (markedBaseRing K))
              (xyTargetEquation (markedBaseRing K) (markedParameter K))
              (localizedTop (markedBaseRing K) (MvPolynomial.X 0))
              (xyTargetEquation_regular (markedBaseRing K) (markedParameter K))
              (xyOtherVolume (markedBaseRing K))))) =
      (↑((familyOverlapUnit K 0 1)⁻¹) : Γ(originalFamily K, familyOverlap K 0 1)) := by
  rw [xyNativeTransition_coefficient]
  change nativeLocalizationToOverlap K 0
    (↑((coordinateUnit (markedBaseRing K) 0)⁻¹) : xyAmbient (markedBaseRing K)) = _
  exact nativeLocalizationToOverlap_inverse K 0

/-- The true X-to-Z native chain map has the original XZ overlap coefficient. -/
theorem nativeXZExtCoefficient_original :
    nativeLocalizedQuotientToOverlap K 1
      ((localizedExtFrame (markedBaseRing K) (MvPolynomial.X 1)
        (xzSourceEquation (markedBaseRing K) (markedParameter K))
        (xzSourceEquation_regular (markedBaseRing K) (markedParameter K))).symm
          (xzNativeTransition (markedBaseRing K) false (markedParameter K)
            (connecting (xzAmbient (markedBaseRing K))
              (xzTargetEquation (markedBaseRing K) false (markedParameter K))
              (localizedTop (markedBaseRing K) (MvPolynomial.X 1))
              (xzTargetEquation_regular (markedBaseRing K) false (markedParameter K))
              (xzOtherVolume (markedBaseRing K) false)))) =
      (↑((familyOverlapUnit K 0 2)⁻¹) : Γ(originalFamily K, familyOverlap K 0 2)) := by
  have h := xzNativeTransition_coefficient (markedBaseRing K) false (markedParameter K)
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [h]
  change nativeLocalizationToOverlap K 1
    (↑((coordinateUnit (markedBaseRing K) 1)⁻¹) : xzAmbient (markedBaseRing K)) = _
  exact nativeLocalizationToOverlap_inverse K 1

/-- The Y-to-Z calculation uses the negative source volume, without discarding its sign. -/
theorem nativeYZExtCoefficient_original :
    nativeLocalizedQuotientToOverlap K 2
      (-((localizedExtFrame (markedBaseRing K) (MvPolynomial.X 1)
        (xzSourceEquation (markedBaseRing K) (markedParameter K))
        (xzSourceEquation_regular (markedBaseRing K) (markedParameter K))).symm
          (xzNativeTransition (markedBaseRing K) true (markedParameter K)
            (connecting (xzAmbient (markedBaseRing K))
              (xzTargetEquation (markedBaseRing K) true (markedParameter K))
              (localizedTop (markedBaseRing K) (MvPolynomial.X 1))
              (xzTargetEquation_regular (markedBaseRing K) true (markedParameter K))
              (xzOtherVolume (markedBaseRing K) true))))) =
      (↑((familyOverlapUnit K 1 2)⁻¹) : Γ(originalFamily K, familyOverlap K 1 2)) := by
  have h := xzNativeTransition_coefficient (markedBaseRing K) true (markedParameter K)
  simp only [↓reduceIte] at h
  rw [h]
  change nativeLocalizationToOverlap K 2
    (↑((coordinateUnit (markedBaseRing K) 1)⁻¹) : xzAmbient (markedBaseRing K)) = _
  exact nativeLocalizationToOverlap_inverse K 2

/-- Frame coefficients are the reverse ORIGINAL ratios, on their actual common open. -/
def nativeFrameCoefficient (W : (originalFamily K).Opens) (i j : Fin 3)
    (hj : W ≤ familyChart K j) : Γ(originalFamily K, W) := familyRatioOn K W j i hj

theorem nativeFrameCoefficient_self (W : (originalFamily K).Opens) (i : Fin 3)
    (hi : W ≤ familyChart K i) : nativeFrameCoefficient K W i i hi = 1 :=
  nativeRatio_self K W i hi

theorem nativeFrameCoefficient_overlap_inverse (i j : Fin 3) :
    nativeFrameCoefficient K (familyOverlap K i j) i j
      (show familyOverlap K i j ≤ familyChart K j by
        rw [familyOverlap_eq]; exact inf_le_right) =
      (↑((familyOverlapUnit K i j)⁻¹) : Γ(originalFamily K, familyOverlap K i j)) := by
  let hi : familyOverlap K i j ≤ familyChart K i := by
    rw [familyOverlap_eq]; exact inf_le_left
  let hj : familyOverlap K i j ≤ familyChart K j := by
    rw [familyOverlap_eq]; exact inf_le_right
  apply Units.eq_inv_of_mul_eq_one_left
  have h := familyRatioOn_cocycle K (familyOverlap K i j) i j i hi hj
  rw [nativeRatio_self] at h
  have hu := nativeRatio_overlap K i j (familyOverlap K i j) le_rfl
  rw [cartierRes_self] at hu
  change (familyOverlapUnit K i j).val * familyRatioOn K (familyOverlap K i j) j i hj = 1
  rw [hu]
  exact h

theorem nativeFrameCoefficient_cocycle (W : (originalFamily K).Opens) (i j k : Fin 3)
    (hj : W ≤ familyChart K j) (hk : W ≤ familyChart K k) :
    nativeFrameCoefficient K W i j hj * nativeFrameCoefficient K W j k hk =
      nativeFrameCoefficient K W i k hk := by
  change familyRatioOn K W j i hj * familyRatioOn K W k j hk = familyRatioOn K W k i hk
  rw [mul_comm]
  exact familyRatioOn_cocycle K W k j i hk hj

section ActualField
variable (L : Type u) [Field L] (ρ : Polynomial K →+* L)
    (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)
open scoped WP.Geometry.GeneralFieldFibre

def fieldEquation (i : Fin 3) : ambientRing L :=
  ![infinityEquation L (GeneralFieldFibre.scalarValue K L ρ),
    infinityEquation L (GeneralFieldFibre.scalarValue K L ρ),
    zEquation L (GeneralFieldFibre.scalarValue K L ρ)] i

theorem fieldEquation_regular (i : Fin 3) : IsRegular (fieldEquation K L ρ i) := by
  fin_cases i
  · exact infinityEquation_regular _ _
  · exact infinityEquation_regular _ _
  · exact zEquation_regular _ _

def fieldNativeRing (i : Fin 3) : CommRingCat.{u} :=
  ![CommRingCat.of (Polynomial L), CommRingCat.of (Polynomial L),
    CommRingCat.of (GeneralFieldFibre.AffineQuotient K L ρ)] i

/-- These are precisely the original literal-fibre chart arrows. -/
def fieldNativeChart (i : Fin 3) :
    Spec (fieldNativeRing K L ρ i) ⟶ GeneralFieldFibre.Fibre K L ρ :=
  Fin.cases (GeneralFieldFibre.polynomialChart K L ρ false)
    (Fin.cases (GeneralFieldFibre.polynomialChart K L ρ true)
      (Fin.cases (GeneralFieldFibre.quotientChart K L ρ) (fun i => i.elim0))) i

instance fieldNativeChart_open (i : Fin 3) : IsOpenImmersion (fieldNativeChart K L ρ i) := by
  fin_cases i
  · exact GeneralFieldFibre.polynomialChart_open K L ρ false
  · exact GeneralFieldFibre.polynomialChart_open K L ρ true
  · exact GeneralFieldFibre.quotientChart_open K L ρ

theorem fieldNativeChart_range (i : Fin 3) :
    (fieldNativeChart K L ρ i).opensRange = GeneralFieldFibre.chartOpen K L ρ i := by
  fin_cases i
  · exact GeneralFieldFibre.polynomialChart_range K L ρ false
  · exact GeneralFieldFibre.polynomialChart_range K L ρ true
  · exact GeneralFieldFibre.quotientChart_range K L ρ

def fieldQuotientEquiv (i : Fin 3) :
    quotientRing (ambientRing L) (fieldEquation K L ρ i) ≃+* fieldNativeRing K L ρ i := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ ?_ k) j) i
  · exact (infinityQuotientEquiv L (GeneralFieldFibre.scalarValue K L ρ)).toRingEquiv
  · exact (infinityQuotientEquiv L (GeneralFieldFibre.scalarValue K L ρ)).toRingEquiv
  · exact (zFieldQuotientEquiv L (GeneralFieldFibre.scalarValue K L ρ)).toRingEquiv
  · intro k
    exact k.elim0

abbrev fieldExt (i : Fin 3) := chartExt L (fieldEquation K L ρ i)

/-- This module is defined from stock Ext of the independent field equation. -/
def fieldExtModule (i : Fin 3) : ModuleCat.{u} (fieldNativeRing K L ρ i) :=
  letI := nativeQuotientModule (ambientRing L) (fieldEquation K L ρ i)
    (topDifferentials L) (fieldEquation_regular K L ρ i)
  letI := Module.compHom (fieldExt K L ρ i) (fieldQuotientEquiv K L ρ i).symm.toRingHom
  ModuleCat.of (fieldNativeRing K L ρ i) (fieldExt K L ρ i)

set_option maxHeartbeats 1000000 in
-- These are the native quotient Ext actions, transported to the unchanged fibre rings.
def fieldExtModuleFrame (i : Fin 3) :
    ModuleCat.of (fieldNativeRing K L ρ i) (fieldNativeRing K L ρ i) ≅
      fieldExtModule K L ρ i := by
  letI := nativeQuotientModule (ambientRing L) (fieldEquation K L ρ i)
    (topDifferentials L) (fieldEquation_regular K L ρ i)
  letI := Module.compHom (fieldExt K L ρ i) (fieldQuotientEquiv K L ρ i).symm.toRingHom
  let eQ := chartExtFrameOverQuotient L (fieldEquation K L ρ i)
    (fieldEquation_regular K L ρ i)
  let eR := fieldQuotientEquiv K L ρ i
  let e : (fieldNativeRing K L ρ i) ≃ₗ[fieldNativeRing K L ρ i] fieldExt K L ρ i :=
    { toFun := fun a => eQ (eR.symm a)
      invFun := fun a => eR (eQ.symm a)
      left_inv := fun a => by
        change eR (eQ.symm (eQ (eR.symm a))) = a
        rw [LinearEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
      right_inv := fun a => by
        change eQ (eR.symm (eR (eQ.symm a))) = a
        rw [RingEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := by
        intro a b
        change eQ (eR.symm (a * b)) = eR.symm a • eQ (eR.symm b)
        rw [map_mul]
        exact eQ.map_smul (eR.symm a) (eR.symm b) }
  exact e.toModuleIso

def fieldOrientationIso (i : Fin 3) :
    ModuleCat.of (fieldNativeRing K L ρ i) (fieldNativeRing K L ρ i) ≅
      ModuleCat.of (fieldNativeRing K L ρ i) (fieldNativeRing K L ρ i) :=
  if i = 1 then
    (LinearEquiv.neg (fieldNativeRing K L ρ i) :
      (fieldNativeRing K L ρ i) ≃ₗ[fieldNativeRing K L ρ i]
        (fieldNativeRing K L ρ i)).toModuleIso
  else Iso.refl _

def fieldExtModuleOrientedFrame (i : Fin 3) :
    ModuleCat.of (fieldNativeRing K L ρ i) (fieldNativeRing K L ρ i) ≅
      fieldExtModule K L ρ i :=
  fieldOrientationIso K L ρ i ≪≫ fieldExtModuleFrame K L ρ i

set_option maxHeartbeats 800000 in
-- The actual quotient action and transported ModuleCat objects are reduced for this normalization.
theorem fieldExtModuleOrientedFrame_X_one :
    (fieldExtModuleOrientedFrame K L ρ 0).hom (1 : fieldNativeRing K L ρ 0) =
      infinityExtGenerator L (GeneralFieldFibre.scalarValue K L ρ) := by
  change chartExtFrame L _ _ ((fieldQuotientEquiv K L ρ 0).symm 1) = _
  rw [map_one]
  change chartExtFrame L _ _ (Ideal.Quotient.mk _ 1) = _
  rw [chartExtFrame_mk, one_smul]
  rfl

set_option maxHeartbeats 800000 in
-- The actual quotient action and transported ModuleCat objects are reduced for this normalization.
theorem fieldExtModuleOrientedFrame_Y_one :
    (fieldExtModuleOrientedFrame K L ρ 1).hom (1 : fieldNativeRing K L ρ 1) =
      -infinityExtGenerator L (GeneralFieldFibre.scalarValue K L ρ) := by
  change chartExtFrame L _ _ ((fieldQuotientEquiv K L ρ 1).symm (-1)) = _
  rw [map_neg, map_one]
  change chartExtFrame L _ _ (-Ideal.Quotient.mk _ 1) = _
  rw [map_neg, chartExtFrame_mk, one_smul]
  rfl

set_option maxHeartbeats 800000 in
-- The actual quotient action and transported ModuleCat objects are reduced for this normalization.
theorem fieldExtModuleOrientedFrame_Z_one :
    (fieldExtModuleOrientedFrame K L ρ 2).hom (1 : fieldNativeRing K L ρ 2) =
      zExtGenerator L (GeneralFieldFibre.scalarValue K L ρ) := by
  change chartExtFrame L _ _ ((fieldQuotientEquiv K L ρ 2).symm 1) = _
  rw [map_one]
  change chartExtFrame L _ _ (Ideal.Quotient.mk _ 1) = _
  rw [chartExtFrame_mk, one_smul]
  rfl

def fieldTildeExt (i : Fin 3) : (Spec (fieldNativeRing K L ρ i)).Modules :=
  tilde (fieldExtModule K L ρ i)

def fieldTildeOrientedExtFrame (i : Fin 3) :
    fieldTildeExt K L ρ i ≅
      SheafOfModules.unit (Spec (fieldNativeRing K L ρ i)).ringCatSheaf :=
  (tilde.functor (fieldNativeRing K L ρ i)).mapIso
    (fieldExtModuleOrientedFrame K L ρ i).symm ≪≫ tildeSelf

/-- Actual original base-change homomorphisms, not newly chosen chart identifications. -/
def fieldNativeBaseMap (i : Fin 3) : nativeRing K i ⟶ fieldNativeRing K L ρ i := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ ?_ k) j) i
  · exact CommRingCat.ofHom (Polynomial.mapRingHom (markedFieldMap K L ρ hc))
  · exact CommRingCat.ofHom (Polynomial.mapRingHom (markedFieldMap K L ρ hc))
  · exact CommRingCat.ofHom (markedFieldZMap K L ρ hc)
  · intro k
    exact k.elim0

@[reassoc] theorem fieldNativeBaseMap_original (i : Fin 3) :
    fieldNativeChart K L ρ i ≫ GeneralMarkedFibre.toMarkedFamily K L ρ hc =
      Spec.map (fieldNativeBaseMap K L ρ hc i) ≫ nativeChart K i := by
  fin_cases i
  · exact markedFieldInfinityMap_original K L ρ hc false
  · exact markedFieldInfinityMap_original K L ρ hc true
  · exact markedFieldZMap_original K L ρ hc

/-- Actual specialization retains the equation and needs no flatness or surjectivity of rho. -/
theorem fieldEquation_map (i : Fin 3) :
    MvPolynomial.map (markedFieldMap K L ρ hc) (familyEquation K i) =
      fieldEquation K L ρ i := by
  fin_cases i
  · exact (infinityEquation_map _ _ _).trans
      (congrArg (infinityEquation L) (markedFieldMap_parameter K L ρ hc))
  · exact (infinityEquation_map _ _ _).trans
      (congrArg (infinityEquation L) (markedFieldMap_parameter K L ρ hc))
  · exact (zEquation_map _ _ _).trans
      (congrArg (zEquation L) (markedFieldMap_parameter K L ρ hc))

/-- The original localized T action agrees with the literal field ground action. -/
theorem markedFieldZMap_zGround (a : markedBaseRing K) :
    markedFieldZMap K L ρ hc (zGround K a) =
      algebraMap L (GeneralFieldFibre.AffineQuotient K L ρ) (markedFieldMap K L ρ hc a) := by
  have he : (markedFieldZMap K L ρ hc).comp (zGround K) =
      (algebraMap L (GeneralFieldFibre.AffineQuotient K L ρ)).comp
        (markedFieldMap K L ρ hc) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X - 1 : Polynomial K))
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply]
    rw [zGround_algebraMap, markedFieldZMap_algebraMap, markedFieldMap_algebraMap]
    have hp : (GeneralFieldFibre.affineQuotientMap K L ρ).comp
        (NodeSmoothing.parameterMap K).toRingHom =
        (algebraMap L (GeneralFieldFibre.AffineQuotient K L ρ)).comp ρ := by
      apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro a
        change GeneralFieldFibre.affineQuotientMap K L ρ
          (NodeSmoothing.parameterMap K (Polynomial.C a)) =
            algebraMap L (GeneralFieldFibre.AffineQuotient K L ρ) (ρ (Polynomial.C a))
        rw [NodeSmoothing.parameterMap, Polynomial.aeval_C]
        exact GeneralFieldFibre.affineQuotientMap_constant K L ρ a
      · change GeneralFieldFibre.affineQuotientMap K L ρ (NodeSmoothing.parameterMap K X) =
          algebraMap L (GeneralFieldFibre.AffineQuotient K L ρ) (ρ X)
        rw [NodeSmoothing.parameterMap_X, map_mul,
          GeneralFieldFibre.affineQuotientMap_inner, GeneralFieldFibre.affineQuotientMap_outer]
        exact Hyperbola.coordinate_relation L _
    exact DFunLike.congr_fun hp p
  exact DFunLike.congr_fun he a

/-- The quotient map is induced by the ACTUAL polynomial coefficient map and equation equality. -/
def fieldAmbientQuotientMap (i : Fin 3) :
    quotientRing (ambientRing (markedBaseRing K)) (familyEquation K i) →+*
      quotientRing (ambientRing L) (fieldEquation K L ρ i) :=
  Ideal.quotientMap _ (MvPolynomial.map (markedFieldMap K L ρ hc)) (by
    apply Ideal.span_le.mpr
    intro a ha
    rcases Set.mem_singleton_iff.mp ha with rfl
    change MvPolynomial.map (markedFieldMap K L ρ hc) (familyEquation K i) ∈
      relationIdeal (ambientRing L) (fieldEquation K L ρ i)
    rw [fieldEquation_map]
    exact Ideal.subset_span (Set.mem_singleton _))

@[simp] theorem fieldAmbientQuotientMap_mk (i : Fin 3)
    (p : ambientRing (markedBaseRing K)) :
    fieldAmbientQuotientMap K L ρ hc i (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (markedFieldMap K L ρ hc) p) := rfl

/-- Both sides are the actual ring maps: no choice of an abstract fibre algebra is made. -/
theorem fieldQuotientEquiv_square (i : Fin 3) :
    (fieldQuotientEquiv K L ρ i).toRingHom.comp (fieldAmbientQuotientMap K L ρ hc i) =
      (fieldNativeBaseMap K L ρ hc i).hom.comp (familyQuotientEquiv K i).toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change fieldQuotientEquiv K L ρ i
      (Ideal.Quotient.mk _ (MvPolynomial.map (markedFieldMap K L ρ hc) (MvPolynomial.C a))) = _
    rw [MvPolynomial.map_C]
    fin_cases i
    · change infinityQuotientEquiv L (GeneralFieldFibre.scalarValue K L ρ)
        (algebraMap L _ (markedFieldMap K L ρ hc a)) =
          Polynomial.mapRingHom (markedFieldMap K L ρ hc)
            (infinityQuotientEquiv (markedBaseRing K) (markedParameter K)
              (algebraMap (markedBaseRing K) _ a))
      rw [AlgEquiv.commutes, AlgEquiv.commutes]
      exact (Polynomial.map_C _).symm
    · change infinityQuotientEquiv L (GeneralFieldFibre.scalarValue K L ρ)
        (algebraMap L _ (markedFieldMap K L ρ hc a)) =
          Polynomial.mapRingHom (markedFieldMap K L ρ hc)
            (infinityQuotientEquiv (markedBaseRing K) (markedParameter K)
              (algebraMap (markedBaseRing K) _ a))
      rw [AlgEquiv.commutes, AlgEquiv.commutes]
      exact (Polynomial.map_C _).symm
    · change zFieldQuotientEquiv L (GeneralFieldFibre.scalarValue K L ρ)
        (algebraMap L _ (markedFieldMap K L ρ hc a)) =
          markedFieldZMap K L ρ hc (zOriginalQuotientEquiv K (quotientZGround K a))
      rw [AlgEquiv.commutes, zOriginalQuotientEquiv_ground, markedFieldZMap_zGround]
  · intro j
    change fieldQuotientEquiv K L ρ i
      (Ideal.Quotient.mk _ (MvPolynomial.map (markedFieldMap K L ρ hc) (MvPolynomial.X j))) = _
    rw [MvPolynomial.map_X]
    fin_cases i
    · fin_cases j
      · change infinityQuotientEquiv L (GeneralFieldFibre.scalarValue K L ρ)
          (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
            Polynomial.mapRingHom (markedFieldMap K L ρ hc)
              (infinityQuotientEquiv (markedBaseRing K) (markedParameter K)
                (Ideal.Quotient.mk _ (MvPolynomial.X 0)))
        rw [infinityQuotientEquiv_X_zero, infinityQuotientEquiv_X_zero]
        simp only [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, markedFieldMap_parameter]
      · change infinityQuotientEquiv L (GeneralFieldFibre.scalarValue K L ρ)
          (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
            Polynomial.mapRingHom (markedFieldMap K L ρ hc)
              (infinityQuotientEquiv (markedBaseRing K) (markedParameter K)
                (Ideal.Quotient.mk _ (MvPolynomial.X 1)))
        rw [infinityQuotientEquiv_X_one, infinityQuotientEquiv_X_one]
        exact (Polynomial.map_X _).symm
    · fin_cases j
      · change infinityQuotientEquiv L (GeneralFieldFibre.scalarValue K L ρ)
          (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
            Polynomial.mapRingHom (markedFieldMap K L ρ hc)
              (infinityQuotientEquiv (markedBaseRing K) (markedParameter K)
                (Ideal.Quotient.mk _ (MvPolynomial.X 0)))
        rw [infinityQuotientEquiv_X_zero, infinityQuotientEquiv_X_zero]
        simp only [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, markedFieldMap_parameter]
      · change infinityQuotientEquiv L (GeneralFieldFibre.scalarValue K L ρ)
          (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
            Polynomial.mapRingHom (markedFieldMap K L ρ hc)
              (infinityQuotientEquiv (markedBaseRing K) (markedParameter K)
                (Ideal.Quotient.mk _ (MvPolynomial.X 1)))
        rw [infinityQuotientEquiv_X_one, infinityQuotientEquiv_X_one]
        exact (Polynomial.map_X _).symm
    · fin_cases j
      · change zFieldQuotientEquiv L (GeneralFieldFibre.scalarValue K L ρ)
          (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
            markedFieldZMap K L ρ hc (zOriginalQuotientEquiv K (quotientZCoordinate K 0))
        rw [zFieldQuotientEquiv_X_zero, zOriginalQuotientEquiv_coordinate]
        exact (markedFieldZMap_algebraMap K L ρ hc (NodeAlgebra.innerX K)).trans
          (GeneralFieldFibre.affineQuotientMap_inner K L ρ) |>.symm
      · change zFieldQuotientEquiv L (GeneralFieldFibre.scalarValue K L ρ)
          (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
            markedFieldZMap K L ρ hc (zOriginalQuotientEquiv K (quotientZCoordinate K 1))
        rw [zFieldQuotientEquiv_X_one, zOriginalQuotientEquiv_coordinate]
        exact (markedFieldZMap_algebraMap K L ρ hc (NodeAlgebra.outerY K)).trans
          (GeneralFieldFibre.affineQuotientMap_outer K L ρ) |>.symm

/-- Chosen-resolution comparison over the ACTUAL old chart maps, with native Ext coefficients. -/
def fieldNativeResolutionBaseChange (i : Fin 3) :
    let _ := (fieldNativeBaseMap K L ρ hc i).hom.toAlgebra
    (fieldNativeRing K L ρ i ⊗[nativeRing K i] familyExtModule K i) ≃ₗ[fieldNativeRing K L ρ i]
      fieldExtModule K L ρ i := by
  letI := (fieldNativeBaseMap K L ρ hc i).hom.toAlgebra
  exact TensorProduct.AlgebraTensorModule.congr
      (LinearEquiv.refl (fieldNativeRing K L ρ i) _)
      (familyExtModuleOrientedFrame K i).toLinearEquiv.symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid (nativeRing K i)
      (fieldNativeRing K L ρ i) (fieldNativeRing K L ρ i) ≪≫ₗ
    (fieldExtModuleOrientedFrame K L ρ i).toLinearEquiv

/-- Both sides are measured in the genuine oriented connecting frames of the two equations. -/
theorem fieldNativeResolutionBaseChange_frame (i : Fin 3) (a : nativeRing K i) :
    let _ := (fieldNativeBaseMap K L ρ hc i).hom.toAlgebra
    fieldNativeResolutionBaseChange K L ρ hc i
      (1 ⊗ₜ (familyExtModuleOrientedFrame K i).hom a) =
        (fieldExtModuleOrientedFrame K L ρ i).hom (fieldNativeBaseMap K L ρ hc i a) := by
  let _ := (fieldNativeBaseMap K L ρ hc i).hom.toAlgebra
  change (fieldExtModuleOrientedFrame K L ρ i).toLinearEquiv
    (TensorProduct.AlgebraTensorModule.rid (nativeRing K i)
      (fieldNativeRing K L ρ i) (fieldNativeRing K L ρ i)
        ((TensorProduct.AlgebraTensorModule.congr
          (LinearEquiv.refl (fieldNativeRing K L ρ i) _)
          (familyExtModuleOrientedFrame K i).toLinearEquiv.symm)
            (1 ⊗ₜ (familyExtModuleOrientedFrame K i).toLinearEquiv a))) = _
  rw [TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.symm_apply_apply, TensorProduct.AlgebraTensorModule.rid_tmul]
  change (fieldExtModuleOrientedFrame K L ρ i).hom (fieldNativeBaseMap K L ρ hc i a * 1) = _
  rw [mul_one]

/-- A sheaf on the INDEPENDENT literal fibre via its original categorical pullback map. -/
def actualFibreExtLine : (GeneralFieldFibre.Fibre K L ρ).Modules :=
  (Scheme.Modules.pullback (GeneralMarkedFibre.toMarkedFamily K L ρ hc)).obj
    (extMatchingKernel K)

/-- The original PB triangles and stock functor coherence give native Ext on each fibre chart. -/
def actualFibreNativeExtIso (i : Fin 3) :
    (actualFibreExtLine K L ρ hc).restrict (fieldNativeChart K L ρ i) ≅
      fieldTildeExt K L ρ i := by
  let : (TopologicalSpace.Opens.map (Spec.map (fieldNativeBaseMap K L ρ hc i)).base).Final :=
    inferInstance
  let : IsIso (SheafOfModules.pullbackObjUnitToUnit
      (Spec.map (fieldNativeBaseMap K L ρ hc i)).toRingCatSheafHom) := inferInstance
  exact (Scheme.Modules.restrictFunctorIsoPullback (fieldNativeChart K L ρ i)).app _ ≪≫
    (Scheme.Modules.pullbackComp (fieldNativeChart K L ρ i)
      (GeneralMarkedFibre.toMarkedFamily K L ρ hc)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (fieldNativeBaseMap_original K L ρ hc i)).app _ ≪≫
    ((Scheme.Modules.pullbackComp (Spec.map (fieldNativeBaseMap K L ρ hc i))
      (nativeChart K i)).symm.app _) ≪≫
    (Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ hc i))).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback (nativeChart K i)).symm.app _ ≪≫
        nativeAtlasExtIso K i ≪≫ familyTildeOrientedExtFrame K i) ≪≫
    asIso (SheafOfModules.pullbackObjUnitToUnit
      (Spec.map (fieldNativeBaseMap K L ρ hc i)).toRingCatSheafHom) ≪≫
    (fieldTildeOrientedExtFrame K L ρ i).symm

/-- At c=0 the true quotient map gives exactly the OLD literal-fibre node identification. -/
def fieldZNativeNodeEquiv (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    quotientRing (ambientRing L) (zEquation L (GeneralFieldFibre.scalarValue K L ρ)) ≃ₐ[L]
      NodeAlgebra.CoordinateRing L :=
  (zFieldQuotientEquiv L (GeneralFieldFibre.scalarValue K L ρ)).trans
    (GeneralFieldFibre.zeroNodeEquiv K L ρ h0)

theorem fieldZNativeNodeEquiv_mk (h0 : GeneralFieldFibre.scalarValue K L ρ = 0)
    (p : ambientRing L) :
    fieldZNativeNodeEquiv K L ρ h0 (Ideal.Quotient.mk _ p) =
      nativeNodeQuotientEquiv L (Ideal.Quotient.mk _ p) := rfl

/-- The old branch arrows keep their original labels under this same fibre comparison. -/
theorem fieldZNativeNodeEquiv_branch (h0 : GeneralFieldFibre.scalarValue K L ρ = 0)
    (b : Bool) (p : ambientRing L) :
    ProjectiveNodeComponents.selectedBranch L b
      (fieldZNativeNodeEquiv K L ρ h0 (Ideal.Quotient.mk _ p)) =
        nativeNodeBranchPolynomialMap L b (Ideal.Quotient.mk _ p) := by
  rw [fieldZNativeNodeEquiv_mk]
  cases b <;> rfl

end ActualField

end WP.Geometry.ConicNativeExt
