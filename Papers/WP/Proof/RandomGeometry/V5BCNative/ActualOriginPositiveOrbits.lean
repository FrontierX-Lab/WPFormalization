import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDeckFaceAction
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginKleinContactRoof

/-! Positive physical roof polygons form a finite family in the actual
deck quotient, including nontriangular original faces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

/-- Projective Klein action transports the exact convex hull of any subset
of the closed physical disk, including its genuine ideal points. -/
theorem kleinAction_image_convexHull_closed_exact (g : GL (Fin 2) ℝ) (S : Set ℂ)
    (hS : S ⊆ closedBall (0 : ℂ) 1) :
    kleinAction g '' convexHull ℝ S = convexHull ℝ (kleinAction g '' S) := by
  let B := closedBall (0 : ℂ) 1
  let K := kleinAction g
  let J := kleinAction g⁻¹
  have hForward (A : GL (Fin 2) ℝ) (T : Set ℂ) (hT : T ⊆ B) :
      kleinAction A '' convexHull ℝ T ⊆ convexHull ℝ (kleinAction A '' T) :=
    fractionalAffine_image_convexHull_subset (kleinActionNumer A) (kleinActionDenom A)
      (kleinActionNumer_combo A) (kleinActionDenom_combo A) B (convex_closedBall _ _)
      (fun q hq => kleinActionDenom_pos_closed A q (by simpa [B] using hq)) T hT
  refine (hForward g S hS).antisymm ?_
  have hSB : K '' S ⊆ B := by
    rintro _ ⟨q,hq,rfl⟩
    exact kleinAction_maps_closedDisk g (hS hq)
  have hInv : J '' (K '' S) = S := by
    ext q
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      change kleinAction g⁻¹ (kleinAction g u) ∈ S
      rwa [kleinAction_inv_closedDisk _ (hS hu)]
    · intro hq
      exact ⟨K q,⟨q,hq,rfl⟩,kleinAction_inv_closedDisk _ (hS hq)⟩
  intro q hq
  have hqB : q ∈ B := convexHull_min hSB (convex_closedBall _ _) hq
  have hIn : J q ∈ convexHull ℝ (J '' (K '' S)) := hForward g⁻¹ (K '' S) hSB ⟨q,hq,rfl⟩
  rw [hInv] at hIn
  refine ⟨J q,hIn,?_⟩
  simpa only [J,K,inv_inv] using kleinAction_inv_closedDisk g⁻¹ hqB

/-- The original positive face at a physical center, as the convex hull
of all its actual nearest decorated poles. -/
def actualOriginPositiveFace (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) (z : ℍ) : Set ℂ :=
  convexHull ℝ {u | ∃ a : Γ, u = originKleinPole (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))) ∧
    ActualOriginNearest Γ P z a}

/-- Exact deck transport of the actual positive polygon, including every
vertex of a polygon with more than three original contacts. -/
theorem actual_origin_positive_face_deck_transport (Γ : Subgroup SL(2, ℝ))
    (P : SL(2, ℝ)) (g : Γ) (z : ℍ) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ))) ''
      actualOriginPositiveFace Γ P z = actualOriginPositiveFace Γ P (g • z) := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ))
  let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
  let N (w : ℍ) := {u | ∃ a : Γ, u = originKleinPole (M a) ∧ ActualOriginNearest Γ P w a}
  have hD : N z ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨a,rfl,_⟩
    rw [mem_closedBall,dist_zero_right,originKleinPole_norm]
  have hTrans : kleinAction G '' N z = N (g • z) :=
    actual_origin_nearest_poles_deck_transport Γ P g z
  change kleinAction G '' convexHull ℝ (N z) = convexHull ℝ (N (g • z))
  rw [kleinAction_image_convexHull_closed_exact G (N z) hD,hTrans]

/-- The actual labelled complete quotient has finitely many positive
nondegenerate face polygons up to its actual deck action. -/
theorem actual_labelled_positive_face_orbit_representatives_finite {Δ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Δ n) (i : Fin n) :
    let Γ := S.lift.group
    let P := S.atlas.scaling (S.labels i)
    ∃ F : Set (Set ℂ), F.Finite ∧
      ∀ z : ℍ, ActualOriginThreeNearest Γ P z →
        ∃ g : Γ, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ))) ''
          actualOriginPositiveFace Γ P z ∈ F := by
  intro Γ P
  let _ : DiscreteTopology Γ := S.discrete
  let _ : IsCancelSMul Γ ℍ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  obtain ⟨R,hR,hLift⟩ := actual_labelled_three_nearest_compact_representatives S i
  let K := closedBall UpperHalfPlane.I R
  have hKn : K.Nonempty := ⟨UpperHalfPlane.I,mem_closedBall_self hR.le⟩
  have hK := actual_origin_three_nearest_finite_on_compact Γ P p hp hP K
    (isCompact_closedBall _ _) hKn
  refine ⟨actualOriginPositiveFace Γ P '' {z ∈ K | ActualOriginThreeNearest Γ P z},
    hK.image _,?_⟩
  intro z hz
  obtain ⟨g,hg,hCentre⟩ := hLift z hz
  refine ⟨g,?_⟩
  rw [actual_origin_positive_face_deck_transport]
  exact ⟨g • z,⟨hg,hCentre⟩,rfl⟩

end WP.V5.Brownian.BC
