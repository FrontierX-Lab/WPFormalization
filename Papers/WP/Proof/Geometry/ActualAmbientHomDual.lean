import Papers.WP.Proof.Geometry.LocallyFreeModuleHomPullbackIso
import Papers.WP.Proof.Geometry.Node.ProjectiveConicO1GlobalPullback

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.LineFrame
open scoped WP.Geometry.ProjectiveSmoothing
namespace WP.Geometry.OriginalExtAmbientTwist
variable (K : Type) [Field K]

/-- The SAME original family-to-ambient-plane map. -/
abbrev ambientMap : ProjectiveMarkedSmoothing.Family K ⟶ ProjectiveConicO1.plane K :=
  ProjectiveMarkedSmoothing.toTotal K ≫ ProjectiveConicO1.embedding K

/-- The actual positive line from the unchanged original total conic. -/
def positiveLine : (ProjectiveMarkedSmoothing.Family K).Modules :=
  (Scheme.Modules.pullback (ProjectiveMarkedSmoothing.toTotal K)).obj
    (ProjectiveConicO1.conicO1 K)

/-- Independently defined ambient dual of the ACTUAL plane positive O(1). -/
def ambientNegativeLine : (ProjectiveConicO1.plane K).Modules :=
  homSheaf (ProjectiveConicO1.plane K) (ProjectiveConicO1.planeO1 K)
    (SheafOfModules.unit (ProjectiveConicO1.plane K).ringCatSheaf)

/-- Its genuine pullback along the unchanged original family embedding. -/
def ambientDualPullback : (ProjectiveMarkedSmoothing.Family K).Modules :=
  (Scheme.Modules.pullback (ambientMap K)).obj (ambientNegativeLine K)

/-- The actual plane O(1) frames, constructed from original homogeneous degree-one coordinates. -/
def planePositiveOverFrame (i : Fin 3) :
    (ProjectiveConicO1.planeO1 K).over (ProjectiveConicO1.planeChart K i) ≅
      (SheafOfModules.unit (ProjectiveConicO1.plane K).ringCatSheaf).over
        (ProjectiveConicO1.planeChart K i) :=
  ThreeChartLineSheaf.localSheafIso (ProjectiveConicO1.plane K)
    (ProjectiveConicO1.planeChart K) (ProjectiveConicO1.planeTransitions K)
    (ProjectiveConicO1.positiveUnit_cocycle (ProjectiveSmoothing.ambientGrading K)
      MvPolynomial.X (MvPolynomial.isHomogeneous_X (ProjectiveSmoothing.Base K))) i

/-- The SAME original positive line, through the original conic embedding and pullbackComp. -/
def positiveAmbientPullbackIso :
    (Scheme.Modules.pullback (ambientMap K)).obj (ProjectiveConicO1.planeO1 K) ≅
      positiveLine K :=
  (Scheme.Modules.pullbackComp (ProjectiveMarkedSmoothing.toTotal K)
    (ProjectiveConicO1.embedding K)).symm.app (ProjectiveConicO1.planeO1 K) ≪≫
      (Scheme.Modules.pullback (ProjectiveMarkedSmoothing.toTotal K)).mapIso
        (ProjectiveConicO1.o1PullbackIso K)

/-- Isomorphy is proved from the actual plane coordinate cover, without a wanted IsIso input. -/
theorem ambientComparison_isIso :
    IsIso (comparison (ambientMap K) (ProjectiveConicO1.planeO1 K)
      (SheafOfModules.unit (ProjectiveConicO1.plane K).ringCatSheaf)) :=
  comparison_isIso_of_unit_frames (ProjectiveConicO1.plane K) (ProjectiveConicO1.planeO1 K)
    (SheafOfModules.unit (ProjectiveConicO1.plane K).ringCatSheaf) (ambientMap K)
    (ProjectiveConicO1.planeChart K) (ProjectiveConicO1.planeCharts_cover K)
    (planePositiveOverFrame K)

/-- The genuine ambient-dual pullback is the actual O-linear dual of the SAME original P. -/
def ambientDualToPositiveHomIso : ambientDualPullback K ≅
    homSheaf (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
      (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf) := by
  have := ambientComparison_isIso K
  exact asIso (comparison (ambientMap K) (ProjectiveConicO1.planeO1 K)
      (SheafOfModules.unit (ProjectiveConicO1.plane K).ringCatSheaf)) ≪≫
    homIso (ProjectiveMarkedSmoothing.Family K) (positiveAmbientPullbackIso K)
      (unitPullbackIso (ambientMap K))

/-- The ENTIRE comparison arrow uses the original canonical Hom map and original endpoint isos. -/
theorem ambientDualToPositiveHomIso_hom : (ambientDualToPositiveHomIso K).hom =
    comparison (ambientMap K) (ProjectiveConicO1.planeO1 K)
      (SheafOfModules.unit (ProjectiveConicO1.plane K).ringCatSheaf) ≫
    mapHom (ProjectiveMarkedSmoothing.Family K)
      ((Scheme.Modules.pullback (ambientMap K)).obj (ProjectiveConicO1.planeO1 K))
      ((Scheme.Modules.pullback (ambientMap K)).obj
        (SheafOfModules.unit (ProjectiveConicO1.plane K).ringCatSheaf))
      (positiveAmbientPullbackIso K).inv (unitPullbackIso (ambientMap K)).hom := rfl

/-- The plane coordinate chart pulls back to the SAME original family chart. -/
theorem ambient_preimage_planeChart (i : Fin 3) :
    ambientMap K ⁻¹ᵁ ProjectiveConicO1.planeChart K i = OriginalMarkedCartier.familyChart K i :=
  rfl

/-- Actual positive frames are internally produced from the original ambient coordinate frames. -/
def positiveOriginalOverFrame (i : Fin 3) :
    (positiveLine K).over (OriginalMarkedCartier.familyChart K i) ≅
    (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf).over
      (OriginalMarkedCartier.familyChart K i) :=
  (SheafOfModules.overFunctor (ProjectiveMarkedSmoothing.Family K).ringCatSheaf
    (OriginalMarkedCartier.familyChart K i)).mapIso (positiveAmbientPullbackIso K).symm ≪≫
      pulledFrame (ProjectiveConicO1.plane K) (ProjectiveConicO1.planeO1 K)
        (planePositiveOverFrame K i) (ambientMap K)

/-- The true O-linear dual frame of the SAME original P, with no transition model supplied. -/
def dualPositiveOverFrame (i : Fin 3) :
    (homSheaf (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
      (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf)).over
      (OriginalMarkedCartier.familyChart K i) ≅
    (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf).over
      (OriginalMarkedCartier.familyChart K i) :=
  overHomFrameIso (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
    (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf)
    (positiveOriginalOverFrame K i)

/-- Independent ambient-dual frames, transported through the proved ORIGINAL Hom comparison. -/
def ambientDualOverFrame (i : Fin 3) :
    (ambientDualPullback K).over (OriginalMarkedCartier.familyChart K i) ≅
    (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf).over
      (OriginalMarkedCartier.familyChart K i) :=
  (SheafOfModules.overFunctor (ProjectiveMarkedSmoothing.Family K).ringCatSheaf
    (OriginalMarkedCartier.familyChart K i)).mapIso (ambientDualToPositiveHomIso K) ≪≫
      dualPositiveOverFrame K i

end WP.Geometry.OriginalExtAmbientTwist

namespace WP.Geometry.OriginalExtAmbientTwist.FrameTransport
universe u
variable (Z : Scheme.{u}) (A B C : Z.Modules) (U : Z.Opens)

theorem comp_smul (r : Γ(Z, U)) (a : HomSection Z A B U) (b : HomSection Z B C U) :
    a ≫ (r • b) = r • (a ≫ b) := by
  ext V x
  rfl

theorem smul_comp (r : Γ(Z, U)) (a : HomSection Z A B U) (b : HomSection Z B C U) :
    (r • a) ≫ b = r • (a ≫ b) := by
  ext V x
  change (b.val.app V) (Z.presheaf.map V.unop.hom.op r • (a.val.app V) x) =
    Z.presheaf.map V.unop.hom.op r • (b.val.app V) ((a.val.app V) x)
  exact (b.val.app V).hom.map_smul _ _

end WP.Geometry.OriginalExtAmbientTwist.FrameTransport

namespace WP.Geometry.OriginalExtAmbientTwist.ThreeChartFrames
open WP.Geometry.ThreeChartLineSheaf
variable (Z : Scheme) (U : Fin 3 → Z.Opens)
    (g : ∀ i j, Γ(Z, U i ⊓ U j)ˣ) (hg : Cocycle Z U g)

/-- The actual matching relation gives the transition of the actual coefficient equivalences. -/
theorem coefficient_change (W : Z.Opens) (i j : Fin 3) (hi : W ≤ U i) (hj : W ≤ U j)
    (a : sections Z U g W) :
    localFrame Z U g hg j W hj a =
      multiplier Z U g W i j hi hj * localFrame Z U g hg i W hi a := by
  change res Z (le_inf le_rfl hj) (a.val j) =
    multiplier Z U g W i j hi hj * res Z (le_inf le_rfl hi) (a.val i)
  have h := congrArg
    (res Z (show W ≤ W ⊓ (U i ⊓ U j) from le_inf le_rfl (le_inf hi hj))) (a.property i j)
  simpa only [map_mul, res_res, multiplier_restrict] using h

/-- Restrict the actual coordinate frame by the original Hom restriction functor. -/
def frameOn (W : Z.Opens) (i : Fin 3) (hi : W ≤ U i) :
    (lineSheaf Z U g).over W ≅ (SheafOfModules.unit Z.ringCatSheaf).over W :=
  restrictedFrame Z (lineSheaf Z U g) (localSheafIso Z U g hg i) hi

@[simp] theorem frameOn_hom_app (W : Z.Opens) (i : Fin 3) (hi : W ≤ U i)
    (V : (Over W)ᵒᵖ) (x : Γ(lineSheaf Z U g, V.unop.left)) :
    (frameOn Z U g hg W i hi).hom.val.app V x =
      localFrame Z U g hg i V.unop.left (V.unop.hom.le.trans hi) x := rfl

/-- The ENTIRE original coordinate-frame arrows have the actual unit transition. -/
theorem frameOn_hom_change (W : Z.Opens) (i j : Fin 3) (hi : W ≤ U i) (hj : W ≤ U j) :
    (frameOn Z U g hg W j hj).hom =
      multiplier Z U g W i j hi hj • (frameOn Z U g hg W i hi).hom := by
  ext V x
  rw [smul_app, frameOn_hom_app, frameOn_hom_app]
  change localFrame Z U g hg j V.unop.left (V.unop.hom.le.trans hj) x =
    Z.presheaf.map V.unop.hom.op (multiplier Z U g W i j hi hj) *
      localFrame Z U g hg i V.unop.left (V.unop.hom.le.trans hi) x
  exact (coefficient_change Z U g hg V.unop.left i j
    (V.unop.hom.le.trans hi) (V.unop.hom.le.trans hj) x).trans
    (congrArg (fun r => r * localFrame Z U g hg i V.unop.left
      (V.unop.hom.le.trans hi) x) (multiplier_restrict Z U g V.unop.hom.le i j hi hj).symm)

/-- Inverse coordinate frames therefore have the actual reverse transition, without new data. -/
theorem frameOn_inv_change (W : Z.Opens) (i j : Fin 3) (hi : W ≤ U i) (hj : W ≤ U j) :
    (frameOn Z U g hg W j hj).inv =
      multiplier Z U g W j i hj hi • (frameOn Z U g hg W i hi).inv := by
  apply (cancel_mono (frameOn Z U g hg W i hi).hom).mp
  calc
    _ = (frameOn Z U g hg W j hj).inv ≫
        (multiplier Z U g W j i hj hi • (frameOn Z U g hg W j hj).hom) :=
      congrArg (fun t => (frameOn Z U g hg W j hj).inv ≫ t)
        (frameOn_hom_change Z U g hg W j i hj hi)
    _ = multiplier Z U g W j i hj hi •
        ((frameOn Z U g hg W j hj).inv ≫ (frameOn Z U g hg W j hj).hom) :=
      FrameTransport.comp_smul Z _ _ _ W _ _ _
    _ = multiplier Z U g W j i hj hi • 𝟙 _ :=
      congrArg (fun t => multiplier Z U g W j i hj hi • t)
        (frameOn Z U g hg W j hj).inv_hom_id
    _ = multiplier Z U g W j i hj hi •
        ((frameOn Z U g hg W i hi).inv ≫ (frameOn Z U g hg W i hi).hom) :=
      congrArg (fun t => multiplier Z U g W j i hj hi • t)
        (frameOn Z U g hg W i hi).inv_hom_id.symm
    _ = _ := (FrameTransport.smul_comp Z _ _ _ W _ _ _).symm

end WP.Geometry.OriginalExtAmbientTwist.ThreeChartFrames

namespace WP.Geometry.OriginalExtAmbientTwist.FrameTransport
universe u

/-- A genuine GLOBAL module iso transports an existing actual unit frame. -/
def transportUnitFrame (Z : Scheme.{u}) (A B : Z.Modules) (e : A ≅ B) (U : Z.Opens)
    (a : A.over U ≅ (SheafOfModules.unit Z.ringCatSheaf).over U) :
    B.over U ≅ (SheafOfModules.unit Z.ringCatSheaf).over U :=
  (SheafOfModules.overFunctor Z.ringCatSheaf U).mapIso e.symm ≪≫ a

theorem transport_restrict_inv (Z : Scheme.{u}) (A B : Z.Modules) (e : A ≅ B)
    {U W : Z.Opens} (a : A.over U ≅ (SheafOfModules.unit Z.ringCatSheaf).over U) (h : W ≤ U) :
    (restrictedFrame Z B (transportUnitFrame Z A B e U a) h).inv =
      (restrictedFrame Z A a h).inv ≫ e.hom.over W := by
  change restrict Z _ B h (a.inv ≫ e.hom.over U) = _
  rw [restrict_compose, restrict_over]
  rfl

theorem transport_restrict_hom (Z : Scheme.{u}) (A B : Z.Modules) (e : A ≅ B)
    {U W : Z.Opens} (a : A.over U ≅ (SheafOfModules.unit Z.ringCatSheaf).over U) (h : W ≤ U) :
    (restrictedFrame Z B (transportUnitFrame Z A B e U a) h).hom =
      e.inv.over W ≫ (restrictedFrame Z A a h).hom := by
  change restrict Z B _ h (e.inv.over U ≫ a.hom) = _
  rw [restrict_compose, restrict_over]
  rfl

/-- Global endpoint transport preserves a PROVED inverse-frame scalar relation. -/
theorem transport_inv_change (Z : Scheme.{u}) (A B : Z.Modules) (e : A ≅ B)
    {U V W : Z.Opens} (hU : W ≤ U) (hV : W ≤ V)
    (a : A.over U ≅ (SheafOfModules.unit Z.ringCatSheaf).over U)
    (b : A.over V ≅ (SheafOfModules.unit Z.ringCatSheaf).over V) (r : Γ(Z, W))
    (hab : (restrictedFrame Z A b hV).inv = r • (restrictedFrame Z A a hU).inv) :
    (restrictedFrame Z B (transportUnitFrame Z A B e V b) hV).inv =
      r • (restrictedFrame Z B (transportUnitFrame Z A B e U a) hU).inv := by
  calc
    _ = (restrictedFrame Z A b hV).inv ≫ e.hom.over W := transport_restrict_inv Z A B e b hV
    _ = (r • (restrictedFrame Z A a hU).inv) ≫ e.hom.over W :=
      congrArg (fun t => t ≫ e.hom.over W) hab
    _ = r • ((restrictedFrame Z A a hU).inv ≫ e.hom.over W) := smul_comp Z _ _ _ W _ _ _
    _ = _ := congrArg (fun t => r • t) (transport_restrict_inv Z A B e a hU).symm

/-- Global endpoint transport preserves a PROVED coefficient-frame scalar relation. -/
theorem transport_hom_change (Z : Scheme.{u}) (A B : Z.Modules) (e : A ≅ B)
    {U V W : Z.Opens} (hU : W ≤ U) (hV : W ≤ V)
    (a : A.over U ≅ (SheafOfModules.unit Z.ringCatSheaf).over U)
    (b : A.over V ≅ (SheafOfModules.unit Z.ringCatSheaf).over V) (r : Γ(Z, W))
    (hab : (restrictedFrame Z A b hV).hom = r • (restrictedFrame Z A a hU).hom) :
    (restrictedFrame Z B (transportUnitFrame Z A B e V b) hV).hom =
      r • (restrictedFrame Z B (transportUnitFrame Z A B e U a) hU).hom := by
  calc
    _ = e.inv.over W ≫ (restrictedFrame Z A b hV).hom := transport_restrict_hom Z A B e b hV
    _ = e.inv.over W ≫ (r • (restrictedFrame Z A a hU).hom) :=
      congrArg (fun t => e.inv.over W ≫ t) hab
    _ = r • (e.inv.over W ≫ (restrictedFrame Z A a hU).hom) := comp_smul Z _ _ _ W _ _ _
    _ = _ := congrArg (fun t => r • t) (transport_restrict_hom Z A B e a hU).symm

/-- The ORIGINAL local pullback transports a proved frame relation by the ORIGINAL f#. -/
theorem pullFrame_inv_change {S T : Scheme.{u}} (f : S ⟶ T) (A : T.Modules)
    {U V W : T.Opens} (hU : W ≤ U) (hV : W ≤ V)
    (a : A.over U ≅ (SheafOfModules.unit T.ringCatSheaf).over U)
    (b : A.over V ≅ (SheafOfModules.unit T.ringCatSheaf).over V) (r : Γ(T, W))
    (hab : (restrictedFrame T A b hV).inv = r • (restrictedFrame T A a hU).inv) :
    (restrictedFrame S ((Scheme.Modules.pullback f).obj A) (pulledFrame T A b f)
      ((Opens.map f.base).map (homOfLE hV)).le).inv =
    f.app W r • (restrictedFrame S ((Scheme.Modules.pullback f).obj A) (pulledFrame T A a f)
      ((Opens.map f.base).map (homOfLE hU)).le).inv := by
  calc
    _ = (unitPullbackIso f).inv.over (f ⁻¹ᵁ W) ≫
        localPullSection f (SheafOfModules.unit T.ringCatSheaf) A W
          (restrictedFrame T A b hV).inv := pulledFrame_restrict_inv T A b f hV
    _ = (unitPullbackIso f).inv.over (f ⁻¹ᵁ W) ≫
        localPullSection f (SheafOfModules.unit T.ringCatSheaf) A W
          (r • (restrictedFrame T A a hU).inv) :=
      congrArg (fun t => (unitPullbackIso f).inv.over (f ⁻¹ᵁ W) ≫
        localPullSection f (SheafOfModules.unit T.ringCatSheaf) A W t) hab
    _ = (unitPullbackIso f).inv.over (f ⁻¹ᵁ W) ≫
        (f.app W r • localPullSection f (SheafOfModules.unit T.ringCatSheaf) A W
          (restrictedFrame T A a hU).inv) :=
      congrArg (fun t => (unitPullbackIso f).inv.over (f ⁻¹ᵁ W) ≫ t)
        (localPullSection_smul f _ A W r (restrictedFrame T A a hU).inv)
    _ = f.app W r • ((unitPullbackIso f).inv.over (f ⁻¹ᵁ W) ≫
        localPullSection f (SheafOfModules.unit T.ringCatSheaf) A W
          (restrictedFrame T A a hU).inv) := comp_smul S _ _ _ (f ⁻¹ᵁ W) _ _ _
    _ = _ := congrArg (fun t => f.app W r • t) (pulledFrame_restrict_inv T A a f hU).symm

end WP.Geometry.OriginalExtAmbientTwist.FrameTransport

namespace WP.Geometry.OriginalExtAmbientTwist
variable (K : Type) [Field K]

abbrev ambientOverlap (i j : Fin 3) :=
  ProjectiveConicO1.planeChart K i ⊓ ProjectiveConicO1.planeChart K j

def ambientRatioOnOverlap (i j : Fin 3) :
    Γ(ProjectiveConicO1.plane K, ambientOverlap K i j) :=
  ProjectiveConicO1.ratioOn (ProjectiveSmoothing.ambientGrading K) MvPolynomial.X
    (MvPolynomial.isHomogeneous_X (ProjectiveSmoothing.Base K))
    (ambientOverlap K i j) i j inf_le_left

/-- The same plane overlap has the SAME original family overlap as its full inverse image. -/
theorem ambient_preimage_overlap (i j : Fin 3) :
    ambientMap K ⁻¹ᵁ ambientOverlap K i j = OriginalMarkedCartier.familyOverlap K i j := rfl

/-- The actual ambient ratio pulls to the ORIGINAL Xj/Xi family unit, without renormalization. -/
theorem ambient_ratio_pullback (i j : Fin 3) :
    (ambientMap K).app (ambientOverlap K i j) (ambientRatioOnOverlap K i j) =
      (OriginalMarkedCartier.familyOverlapUnit K i j).val := by
  change (ProjectiveMarkedSmoothing.toTotal K ≫ ProjectiveConicO1.embedding K).app
    (ambientOverlap K i j) (ambientRatioOnOverlap K i j) =
    (ProjectiveMarkedSmoothing.toTotal K).app _ (OriginalMarkedCartier.restrictedRatio K i j)
  rw [Scheme.Hom.comp_app]
  change (ProjectiveMarkedSmoothing.toTotal K).app (OriginalMarkedCartier.wholeOverlap K i j)
    ((ProjectiveConicO1.embedding K).app (ambientOverlap K i j) (ambientRatioOnOverlap K i j)) = _
  apply congrArg ((ProjectiveMarkedSmoothing.toTotal K).app
    (OriginalMarkedCartier.wholeOverlap K i j))
  have h := ProjectiveConicO1.embedding_ratioOn K (ambientOverlap K i j)
    (OriginalMarkedCartier.wholeOverlap K i j) le_rfl i j inf_le_left
  change (ProjectiveConicO1.embedding K).appLE (ambientOverlap K i j)
    (ProjectiveConicO1.embedding K ⁻¹ᵁ ambientOverlap K i j) le_rfl
    (ambientRatioOnOverlap K i j) = OriginalMarkedCartier.restrictedRatio K i j at h
  simpa only [Scheme.Hom.appLE_eq_app] using h

theorem familyOverlap_le_left (i j : Fin 3) :
    OriginalMarkedCartier.familyOverlap K i j ≤ OriginalMarkedCartier.familyChart K i := by
  rw [OriginalMarkedCartier.familyOverlap_eq]
  exact inf_le_left

theorem familyOverlap_le_right (i j : Fin 3) :
    OriginalMarkedCartier.familyOverlap K i j ≤ OriginalMarkedCartier.familyChart K j := by
  rw [OriginalMarkedCartier.familyOverlap_eq]
  exact inf_le_right

/-- The actual original positive frames have p_j=(Xj/Xi)p_i as WHOLE unit-to-P arrows. -/
theorem positiveOriginalOverFrame_inv_change (i j : Fin 3) :
    (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
      (positiveOriginalOverFrame K j)
      (familyOverlap_le_right K i j)).inv =
    (OriginalMarkedCartier.familyOverlapUnit K i j).val •
      (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
        (positiveOriginalOverFrame K i)
        (familyOverlap_le_left K i j)).inv := by
  let Z := ProjectiveConicO1.plane K
  let U := ProjectiveConicO1.planeChart K
  let g := ProjectiveConicO1.planeTransitions K
  let hg := ProjectiveConicO1.positiveUnit_cocycle (ProjectiveSmoothing.ambientGrading K)
    MvPolynomial.X (MvPolynomial.isHomogeneous_X (ProjectiveSmoothing.Base K))
  have hm : ThreeChartLineSheaf.multiplier Z U g (ambientOverlap K i j)
      j i inf_le_right inf_le_left = ambientRatioOnOverlap K i j :=
    ProjectiveConicO1.positiveMultiplier (ProjectiveSmoothing.ambientGrading K)
      MvPolynomial.X (MvPolynomial.isHomogeneous_X (ProjectiveSmoothing.Base K))
      (ambientOverlap K i j) j i inf_le_right inf_le_left
  have hs := ThreeChartFrames.frameOn_inv_change Z U g hg
    (ambientOverlap K i j) i j inf_le_left inf_le_right
  rw [hm] at hs
  have hp := FrameTransport.pullFrame_inv_change (ambientMap K) (ProjectiveConicO1.planeO1 K)
    (inf_le_left : ambientOverlap K i j ≤ U i) (inf_le_right : ambientOverlap K i j ≤ U j)
    (planePositiveOverFrame K i) (planePositiveOverFrame K j) (ambientRatioOnOverlap K i j) hs
  rw [ambient_ratio_pullback] at hp
  exact FrameTransport.transport_inv_change (ProjectiveMarkedSmoothing.Family K)
    ((Scheme.Modules.pullback (ambientMap K)).obj (ProjectiveConicO1.planeO1 K))
    (positiveLine K) (positiveAmbientPullbackIso K)
    (familyOverlap_le_left K i j)
    (familyOverlap_le_right K i j)
    (pulledFrame Z (ProjectiveConicO1.planeO1 K) (planePositiveOverFrame K i) (ambientMap K))
    (pulledFrame Z (ProjectiveConicO1.planeO1 K) (planePositiveOverFrame K j) (ambientMap K))
    (OriginalMarkedCartier.familyOverlapUnit K i j).val hp

end WP.Geometry.OriginalExtAmbientTwist

namespace WP.Geometry.OriginalExtAmbientTwist.FrameTransport
universe u

/-- A proved source inverse-frame relation controls actual O-linear Hom coefficients. -/
theorem homFrameCoefficient_change (Z : Scheme.{u}) (A B : Z.Modules) (U : Z.Opens)
    (a b : A.over U ≅ (SheafOfModules.unit Z.ringCatSheaf).over U) (r : Γ(Z, U))
    (hab : b.inv = r • a.inv) {W : Z.Opens} (h : W ≤ U) (φ : HomSection Z A B W) :
    frameCoefficientEquiv Z A B b h φ = Z.presheaf.map (homOfLE h).op r •
      frameCoefficientEquiv Z A B a h φ := by
  change unitSectionLinearEquiv Z B W (restrict Z _ A h b.inv ≫ φ) =
    Z.presheaf.map (homOfLE h).op r •
      unitSectionLinearEquiv Z B W (restrict Z _ A h a.inv ≫ φ)
  rw [hab, restrict_smul, smul_comp (Z := Z)]
  exact (unitSectionLinearEquiv Z B W).map_smul _ _

/-- The ENTIRE original Hom frame has the scalar relation derived from the true source frames. -/
theorem homFrame_change (Z : Scheme.{u}) (A B : Z.Modules) (U : Z.Opens)
    (a b : A.over U ≅ (SheafOfModules.unit Z.ringCatSheaf).over U) (r : Γ(Z, U))
    (hab : b.inv = r • a.inv) :
    (overHomFrameIso Z A B b).hom = r • (overHomFrameIso Z A B a).hom := by
  ext V φ
  rw [smul_app, overHomFrameIso_app, overHomFrameIso_app]
  exact homFrameCoefficient_change Z A B U a b r hab V.unop.hom.le φ

/-- The actual Hom coefficient frame commutes with the ORIGINAL over-site restriction. -/
theorem homFrame_restrict (Z : Scheme.{u}) (A B : Z.Modules) {U W : Z.Opens}
    (a : A.over U ≅ (SheafOfModules.unit Z.ringCatSheaf).over U) (h : W ≤ U) :
    restrict Z (homSheaf Z A B) B h (overHomFrameIso Z A B a).hom =
      (overHomFrameIso Z A B (restrictedFrame Z A a h)).hom := by
  ext V φ
  rw [restrict_app, overHomFrameIso_app, overHomFrameIso_app]
  change frameCoefficientEquiv Z A B a (V.unop.hom.le.trans h) φ =
    frameCoefficientEquiv Z A B (restrictedFrame Z A a h) V.unop.hom.le φ
  rw [frameCoefficientEquiv_apply, frameCoefficientEquiv_apply]
  exact congrArg (fun t => unitSectionEquiv Z B V.unop.left (t ≫ φ))
    (WP.Geometry.ModuleHomSheaf.restrict_comp Z _ A V.unop.hom.le h a.inv).symm

/-- True inverse-frame relations on a common open give the whole restricted Hom frame relation. -/
theorem homFrame_restrict_change (Z : Scheme.{u}) (A B : Z.Modules)
    {U V W : Z.Opens} (hU : W ≤ U) (hV : W ≤ V)
    (a : A.over U ≅ (SheafOfModules.unit Z.ringCatSheaf).over U)
    (b : A.over V ≅ (SheafOfModules.unit Z.ringCatSheaf).over V) (r : Γ(Z, W))
    (hab : (restrictedFrame Z A b hV).inv = r • (restrictedFrame Z A a hU).inv) :
    restrict Z (homSheaf Z A B) B hV (overHomFrameIso Z A B b).hom =
      r • restrict Z (homSheaf Z A B) B hU (overHomFrameIso Z A B a).hom := by
  calc
    _ = (overHomFrameIso Z A B (restrictedFrame Z A b hV)).hom := homFrame_restrict Z A B b hV
    _ = r • (overHomFrameIso Z A B (restrictedFrame Z A a hU)).hom :=
      homFrame_change Z A B W (restrictedFrame Z A a hU) (restrictedFrame Z A b hV) r hab
    _ = _ := congrArg (fun t => r • t) (homFrame_restrict Z A B a hU).symm

end WP.Geometry.OriginalExtAmbientTwist.FrameTransport

namespace WP.Geometry.OriginalExtAmbientTwist
variable (K : Type) [Field K]

/-- Actual dual-P coefficient frames have the same ORIGINAL Xj/Xi relation as native W frames. -/
theorem dualPositiveOverFrame_hom_change (i j : Fin 3) :
    (restrictedFrame (ProjectiveMarkedSmoothing.Family K)
      (homSheaf (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
        (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf))
      (dualPositiveOverFrame K j) (familyOverlap_le_right K i j)).hom =
    (OriginalMarkedCartier.familyOverlapUnit K i j).val •
      (restrictedFrame (ProjectiveMarkedSmoothing.Family K)
        (homSheaf (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
          (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf))
        (dualPositiveOverFrame K i) (familyOverlap_le_left K i j)).hom :=
  FrameTransport.homFrame_restrict_change (ProjectiveMarkedSmoothing.Family K)
    (positiveLine K) (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf)
    (familyOverlap_le_left K i j) (familyOverlap_le_right K i j)
    (positiveOriginalOverFrame K i) (positiveOriginalOverFrame K j)
    (OriginalMarkedCartier.familyOverlapUnit K i j).val
    (positiveOriginalOverFrame_inv_change K i j)

/-- Independently defined ambient-dual frames have the SAME whole original ratio relation. -/
theorem ambientDualOverFrame_hom_change (i j : Fin 3) :
    (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (ambientDualPullback K)
      (ambientDualOverFrame K j) (familyOverlap_le_right K i j)).hom =
    (OriginalMarkedCartier.familyOverlapUnit K i j).val •
      (restrictedFrame (ProjectiveMarkedSmoothing.Family K) (ambientDualPullback K)
        (ambientDualOverFrame K i) (familyOverlap_le_left K i j)).hom :=
  FrameTransport.transport_hom_change (ProjectiveMarkedSmoothing.Family K)
    (homSheaf (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
      (SheafOfModules.unit (ProjectiveMarkedSmoothing.Family K).ringCatSheaf))
    (ambientDualPullback K) (ambientDualToPositiveHomIso K).symm
    (familyOverlap_le_left K i j) (familyOverlap_le_right K i j)
    (dualPositiveOverFrame K i) (dualPositiveOverFrame K j)
    (OriginalMarkedCartier.familyOverlapUnit K i j).val (dualPositiveOverFrame_hom_change K i j)

end WP.Geometry.OriginalExtAmbientTwist
