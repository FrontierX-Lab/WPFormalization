import Papers.WP.Proof.Geometry.ActualFilledNormal.ActualOldPointTensor
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldBallGroupFactors
import Papers.WP.Proof.Geometry.ActualFilledNormal.LocalAtlasBall

/-! On the actual open old window, the observed old ball induces a genuine
map between the old parts of the two filled surfaces with exact new tensor. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.FilledWeightCocycle

section ArbitraryArea
variable (G H : Subgroup SL(2, ℝ))
  [DiscreteTopology G] [IsCancelSMul G ℍ] [DiscreteTopology H] [IsCancelSMul H ℍ]

private def groupRestrictOldOpenBall {o p : ℍ} {r W : ℝ} (hr : 0 ≤ r) (hW : W ≤ r)
    (F : AmbientBall G (OrbitSurface.projection G o) r ≃ᵢ
      AmbientBall H (OrbitSurface.projection H p) r)
    (hRoot : F (ambientBallRoot G (OrbitSurface.projection G o) r hr) =
      ambientBallRoot H (OrbitSurface.projection H p) r hr) :
    ball (OrbitSurface.projection G o) W ≃ᵢ
      ball (OrbitSurface.projection H p) W := by
  let c := ambientBallRoot G (OrbitSurface.projection G o) r hr
  let d := ambientBallRoot H (OrbitSurface.projection H p) r hr
  let a (x : ball (OrbitSurface.projection G o) W) :
      AmbientBall G (OrbitSurface.projection G o) r :=
    ⟨x,x.property.le.trans hW⟩
  let b (y : ball (OrbitSurface.projection H p) W) :
      AmbientBall H (OrbitSurface.projection H p) r :=
    ⟨y,y.property.le.trans hW⟩
  have hFor (x : ball (OrbitSurface.projection G o) W) :
      (F (a x)).val ∈ ball (OrbitSurface.projection H p) W := by
    have h := F.dist_eq (a x) c
    rw [hRoot] at h
    change dist (F (a x)).val (OrbitSurface.projection H p) =
      dist x.val (OrbitSurface.projection G o) at h
    exact mem_ball.mpr (h ▸ x.property)
  have hBack (y : ball (OrbitSurface.projection H p) W) :
      (F.symm (b y)).val ∈ ball (OrbitSurface.projection G o) W := by
    have h := F.symm.dist_eq (b y) d
    have hD : F.symm d = c := F.symm_apply_eq.mpr hRoot.symm
    rw [hD] at h
    change dist (F.symm (b y)).val (OrbitSurface.projection G o) =
      dist y.val (OrbitSurface.projection H p) at h
    exact mem_ball.mpr (h ▸ y.property)
  refine ⟨{toFun := fun x => ⟨(F (a x)).val,hFor x⟩
           invFun := fun y => ⟨(F.symm (b y)).val,hBack y⟩
           left_inv := fun x => by
             apply Subtype.ext
             change (F.symm (F (a x))).val = x.val
             rw [F.symm_apply_apply]
           right_inv := fun y => by
             apply Subtype.ext
             change (F (F.symm (b y))).val = y.val
             rw [F.apply_symm_apply]},
    Isometry.of_dist_eq (fun x y => F.dist_eq (a x) (a y))⟩

private def groupOldWindowInclusion (o : ℍ) (W : ℝ) :
    ball (OrbitSurface.projection G o) W → FilledPoint G :=
  oldPoint G ∘ Subtype.val

private theorem groupOldWindowInclusion_open (o : ℍ) (W : ℝ) :
    IsOpenEmbedding (groupOldWindowInclusion G o W) :=
  (oldPoint_isOpenEmbedding G).comp isOpen_ball.isOpenEmbedding_subtypeVal

/-- The exact old observed ambient-ball isometry restricted to original
open old balls and included into their actual filled surfaces. -/
def groupOldOpenWindowMap {o p : ℍ} {r W : ℝ} (hr : 0 ≤ r) (hPos : 0 < W) (hW : W ≤ r)
    (F : AmbientBall G (OrbitSurface.projection G o) r ≃ᵢ
      AmbientBall H (OrbitSurface.projection H p) r)
    (hRoot : F (ambientBallRoot G (OrbitSurface.projection G o) r hr) =
      ambientBallRoot H (OrbitSurface.projection H p) r hr) :
    OpenPartialHomeomorph (FilledPoint G) (FilledPoint H) := by
  let : Nonempty (ball (OrbitSurface.projection G o) W) :=
    ⟨⟨_,mem_ball_self hPos⟩⟩
  let : Nonempty (ball (OrbitSurface.projection H p) W) :=
    ⟨⟨_,mem_ball_self hPos⟩⟩
  exact (((groupOldWindowInclusion_open G o W).toOpenPartialHomeomorph (groupOldWindowInclusion G o W)).symm.trans
    (groupRestrictOldOpenBall G H hr hW F hRoot).toHomeomorph.toOpenPartialHomeomorph).trans
      ((groupOldWindowInclusion_open H p W).toOpenPartialHomeomorph (groupOldWindowInclusion H p W))

theorem groupOldOpenWindowMap_source {o p : ℍ} {r W : ℝ} (hr : 0 ≤ r) (hPos : 0 < W) (hW : W ≤ r)
    (F : AmbientBall G (OrbitSurface.projection G o) r ≃ᵢ
      AmbientBall H (OrbitSurface.projection H p) r)
    (hRoot : F (ambientBallRoot G (OrbitSurface.projection G o) r hr) =
      ambientBallRoot H (OrbitSurface.projection H p) r hr) :
    (groupOldOpenWindowMap G H hr hPos hW F hRoot).source =
      oldPoint G '' ball (OrbitSurface.projection G o) W := by
  unfold groupOldOpenWindowMap
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.trans_source]
  simp only [OpenPartialHomeomorph.symm_source,IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Homeomorph.toOpenPartialHomeomorph_source,preimage_univ,inter_univ]
  exact image_eq_range _ _ |>.symm

theorem groupOldOpenWindowMap_target {o p : ℍ} {r W : ℝ} (hr : 0 ≤ r) (hPos : 0 < W) (hW : W ≤ r)
    (F : AmbientBall G (OrbitSurface.projection G o) r ≃ᵢ
      AmbientBall H (OrbitSurface.projection H p) r)
    (hRoot : F (ambientBallRoot G (OrbitSurface.projection G o) r hr) =
      ambientBallRoot H (OrbitSurface.projection H p) r hr) :
    (groupOldOpenWindowMap G H hr hPos hW F hRoot).target =
      oldPoint H '' ball (OrbitSurface.projection H p) W := by
  unfold groupOldOpenWindowMap
  rw [OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.trans_target]
  simp only [OpenPartialHomeomorph.symm_target,IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Homeomorph.toOpenPartialHomeomorph_target,preimage_univ,inter_univ]
  exact image_eq_range _ _ |>.symm

/-- The constructed map agrees pointwise with the exact old ball class's
quotient readout on the physical open cover ball. -/
theorem groupOldOpenWindowMap_apply_lift {o p : ℍ} {r W : ℝ} (hr : 0 ≤ r) (hPos : 0 < W) (hW : W ≤ r)
    (F : AmbientBall G (OrbitSurface.projection G o) r ≃ᵢ
      AmbientBall H (OrbitSurface.projection H p) r)
    (hRoot : F (ambientBallRoot G (OrbitSurface.projection G o) r hr) =
      ambientBallRoot H (OrbitSurface.projection H p) r hr)
    (z : ball o W) :
    groupOldOpenWindowMap G H hr hPos hW F hRoot (oldPoint G (OrbitSurface.projection G z.val)) =
      oldPoint H (quotientBallRead G H F
        (⟨z.val,z.property.trans_le hW⟩ : ball o r)) := by
  let x : ball (OrbitSurface.projection G o) W :=
    ⟨OrbitSurface.projection G z.val,
      (OrbitSurface.dist_projection_le G z.val o).trans_lt z.property⟩
  let : Nonempty (ball (OrbitSurface.projection G o) W) :=
    ⟨⟨_,mem_ball_self hPos⟩⟩
  let : Nonempty (ball (OrbitSurface.projection H p) W) :=
    ⟨⟨_,mem_ball_self hPos⟩⟩
  unfold groupOldOpenWindowMap
  change groupOldWindowInclusion H p W ((groupRestrictOldOpenBall G H hr hW F hRoot)
      (((groupOldWindowInclusion_open G o W).toOpenPartialHomeomorph (groupOldWindowInclusion G o W)).symm
        (groupOldWindowInclusion G o W x))) = _
  rw [(groupOldWindowInclusion_open G o W).toOpenPartialHomeomorph_left_inv]
  rfl

/-- Read the same value on any original point of the smaller old window,
regardless of the lift used to represent it in the observed old ball. -/
theorem groupOldOpenWindowMap_apply_point {o p : ℍ} {r W : ℝ} (hr : 0 ≤ r) (hPos : 0 < W) (hW : W ≤ r)
    (F : AmbientBall G (OrbitSurface.projection G o) r ≃ᵢ
      AmbientBall H (OrbitSurface.projection H p) r)
    (hRoot : F (ambientBallRoot G (OrbitSurface.projection G o) r hr) =
      ambientBallRoot H (OrbitSurface.projection H p) r hr)
    (x : AmbientBall G (OrbitSurface.projection G o) r)
    (hx : x.val ∈ ball (OrbitSurface.projection G o) W) :
    groupOldOpenWindowMap G H hr hPos hW F hRoot (oldPoint G x.val) =
      oldPoint H (F x).val := by
  rw [← OrbitSurface.image_ball_projection] at hx
  obtain ⟨z,hz,hx⟩ := hx
  let z' : ball o W := ⟨z,hz⟩
  let zr : ball o r := ⟨z,hz.trans_le hW⟩
  have hF : upstairsBallProjection G zr = x := Subtype.ext hx
  rw [← hx,groupOldOpenWindowMap_apply_lift G H hr hPos hW F hRoot z']
  exact congrArg (fun a => oldPoint H (F a).val) hF

/-- A full quarter unit of old observation radius suffices for the new
exact tensor test on the entire smaller original open old observation. -/
theorem groupOldOpenWindowMap_tensor {o p : ℍ} {r W : ℝ} (hr : 0 < r) (hPos : 0 < W) (hW : W + 1/4 ≤ r)
    (F : AmbientBall G (OrbitSurface.projection G o) r ≃ᵢ
      AmbientBall H (OrbitSurface.projection H p) r)
    (hRoot : F (ambientBallRoot G (OrbitSurface.projection G o) r hr.le) =
      ambientBallRoot H (OrbitSurface.projection H p) r hr.le) :
    GroupFilledTensorPullback G H (groupOldOpenWindowMap G H hr.le hPos (by linarith : W ≤ r) F hRoot) := by
  let hW' : W ≤ r := by linarith
  let e := groupOldOpenWindowMap G H hr.le hPos hW' F hRoot
  intro x hx
  change x ∈ e.source at hx
  rw [groupOldOpenWindowMap_source] at hx
  obtain ⟨q,hq,rfl⟩ := hx
  rw [← OrbitSurface.image_ball_projection] at hq
  obtain ⟨z,hz,rfl⟩ := hq
  obtain ⟨E,_,hRead,hWeight⟩ := old_rooted_ball_recovers_groupModifiedOldFactor G H hr F hRoot
  have hE : (fun w : ℍ => e (oldPoint G (OrbitSurface.projection G w))) =ᶠ[𝓝 z]
      (fun w => oldPoint H (OrbitSurface.projection H (E w))) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (groupOldOpenWindowMap_apply_lift G H hr.le hPos hW' F hRoot ⟨w,hw⟩).trans
      (congrArg (oldPoint H) (hRead ⟨w,hw.trans_le hW'⟩).symm)
  exact group_old_point_tangent_of_lift_and_factors G H e E z hE
    (hWeight z (by linarith [mem_ball.mp hz]))

end ArbitraryArea

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance oldMapFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance oldMapFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance oldMapSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance oldMapSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- Original finite-source name for the same local map. -/
def actualOldOpenWindowMap {o p : ℍ} {r W : ℝ} (hr : 0 ≤ r) (hPos : 0 < W) (hW : W ≤ r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hRoot : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr) :
    OpenPartialHomeomorph (FilledPoint C.lift.group) (FilledPoint D.lift.group) :=
  groupOldOpenWindowMap C.lift.group D.lift.group hr hPos hW F hRoot

theorem actualOldOpenWindowMap_source {o p : ℍ} {r W : ℝ} (hr : 0 ≤ r) (hPos : 0 < W) (hW : W ≤ r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hRoot : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr) :
    (actualOldOpenWindowMap C D hr hPos hW F hRoot).source =
      oldPoint C.lift.group '' ball (OrbitSurface.projection C.lift.group o) W :=
  groupOldOpenWindowMap_source C.lift.group D.lift.group hr hPos hW F hRoot

theorem actualOldOpenWindowMap_target {o p : ℍ} {r W : ℝ} (hr : 0 ≤ r) (hPos : 0 < W) (hW : W ≤ r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hRoot : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr) :
    (actualOldOpenWindowMap C D hr hPos hW F hRoot).target =
      oldPoint D.lift.group '' ball (OrbitSurface.projection D.lift.group p) W :=
  groupOldOpenWindowMap_target C.lift.group D.lift.group hr hPos hW F hRoot

theorem actualOldOpenWindowMap_apply_lift {o p : ℍ} {r W : ℝ} (hr : 0 ≤ r) (hPos : 0 < W) (hW : W ≤ r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hRoot : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr)
    (z : ball o W) :
    actualOldOpenWindowMap C D hr hPos hW F hRoot (oldPoint C.lift.group (OrbitSurface.projection C.lift.group z.val)) =
      oldPoint D.lift.group (quotientBallRead C.lift.group D.lift.group F
        (⟨z.val,z.property.trans_le hW⟩ : ball o r)) :=
  groupOldOpenWindowMap_apply_lift C.lift.group D.lift.group hr hPos hW F hRoot z

theorem actualOldOpenWindowMap_apply_point {o p : ℍ} {r W : ℝ} (hr : 0 ≤ r) (hPos : 0 < W) (hW : W ≤ r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hRoot : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr)
    (x : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r)
    (hx : x.val ∈ ball (OrbitSurface.projection C.lift.group o) W) :
    actualOldOpenWindowMap C D hr hPos hW F hRoot (oldPoint C.lift.group x.val) =
      oldPoint D.lift.group (F x).val :=
  groupOldOpenWindowMap_apply_point C.lift.group D.lift.group hr hPos hW F hRoot x hx

theorem actualOldOpenWindowMap_tensor {o p : ℍ} {r W : ℝ} (hr : 0 < r) (hPos : 0 < W) (hW : W + 1/4 ≤ r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hRoot : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le) :
    FilledTensorPullback C D (actualOldOpenWindowMap C D hr.le hPos (by linarith : W ≤ r) F hRoot) := by
  simpa only [FilledTensorPullback, GroupFilledTensorPullback, actualOldOpenWindowMap,
    groupPointCoefficient_eq_pointCoefficient, filledLocalCoordinateMap] using
    groupOldOpenWindowMap_tensor C.lift.group D.lift.group hr hPos hW F hRoot

end WP.V5.Spectral.ActualFilledNormal
