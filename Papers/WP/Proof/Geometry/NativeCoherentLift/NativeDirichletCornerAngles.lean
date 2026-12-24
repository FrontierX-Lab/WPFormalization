import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Angle
import Papers.WP.Proof.Geometry.ClosedKleinInverseTangent
import Papers.WP.Proof.Geometry.CompactConvexIncidentAngleTotals
import Papers.WP.Proof.Geometry.DeterminantGeometry
import Papers.WP.Proof.Geometry.FiniteConePartitionAngles
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletCyclicBoundary
import Papers.WP.Proof.Geometry.NativeCoherentLift.RealMobiusPhases
import Papers.WP.Proof.Geometry.NormalizedEdgeForms
import Papers.WP.Proof.Geometry.PlanarConeLinkBoundary

/-! A finite positive cone cycle whose adjacent rays really agree fills
the plane, and disjoint openness gives the full geometric angle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric InnerProductGeometry
open scoped Topology

namespace WP.Geometry.ConeAnglePartitions

open WP.Geometry.CornerCones WP.Geometry.CircularSectors WP.Geometry.EuclideanConvexFan

private theorem continuous_cross_from (a : ℂ) : Continuous (fun x : ℂ => cross a x) := by
  unfold cross
  fun_prop

private theorem continuous_cross_to (b : ℂ) : Continuous (fun x : ℂ => cross x b) := by
  unfold cross
  fun_prop

private theorem two_positive_cones_mem_nhds_of_common_ray
    (a b c : ℂ) (hab : 0 < cross a b) (hbc : 0 < cross b c)
    (r : ℝ) (hr : 0 < r) :
    positiveCone a b ∪ positiveCone b c ∈ 𝓝 (r • b) := by
  have h1 : {z : ℂ | 0 < cross a z} ∈ 𝓝 (r • b) :=
    (continuous_cross_from a).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by
      simp only [cross_smul_right]
      exact mul_pos hr hab))
  have h2 : {z : ℂ | 0 < cross z c} ∈ 𝓝 (r • b) :=
    (continuous_cross_to c).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by
      simp only [cross_smul_left]
      exact mul_pos hr hbc))
  filter_upwards [h1,h2] with z h1z h2z
  by_cases hz : 0 ≤ cross b z
  · exact Or.inr ((positiveCone_cross_iff b c z hbc).mpr ⟨hz,h2z.le⟩)
  · rw [not_le, cross_swap b z, neg_lt_zero] at hz
    exact Or.inl ((positiveCone_cross_iff a b z hab).mpr ⟨h1z.le,hz.le⟩)

theorem joined_positive_cones_cover {α : Type*} [Fintype α] [Nonempty α]
    (p : Equiv.Perm α) (a b : α → ℂ)
    (hab : ∀ j, 0 < cross (a j) (b j)) (hJoin : ∀ j, b j = a (p j)) :
    (⋃ j, positiveCone (a j) (b j)) = univ := by
  let T := ⋃ j, positiveCone (a j) (b j)
  let X : Set ℂ := {0}ᶜ
  have hClosed : IsClosed T := isClosed_iUnion_of_finite (fun j =>
    isClosed_positiveCone _ _ (hab j))
  have hOpen : IsOpen (X ∩ T) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hx₀ : x ≠ 0 := hx.1
    have hNear : T ∈ 𝓝 x := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx.2
      obtain ⟨r,s,hr,hs,he⟩ := hi
      by_cases hr₀ : r = 0
      · have hs' : 0 < s := lt_of_le_of_ne hs (by
          intro h
          apply hx₀
          simp [he,hr₀,← h])
        have hxb : x = s • b i := by simp [he,hr₀]
        have hbc : 0 < cross (b i) (b (p i)) := by rw [hJoin i]; exact hab (p i)
        have hh := two_positive_cones_mem_nhds_of_common_ray (a i) (b i) (b (p i))
          (hab i) hbc s hs'
        rw [← hxb,hJoin i] at hh
        exact mem_of_superset hh fun _ h =>
          h.elim (fun h => mem_iUnion.mpr ⟨i,by rwa [hJoin i]⟩)
            (fun h => mem_iUnion.mpr ⟨p i,h⟩)
      · have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm hr₀)
        by_cases hs₀ : s = 0
        · have hxa : x = r • a i := by simp [he,hs₀]
          have hp : b (p.symm i) = a i := by simpa using hJoin (p.symm i)
          have hpCross : 0 < cross (a (p.symm i)) (a i) := by
            rw [← hp]
            exact hab _
          have hh := two_positive_cones_mem_nhds_of_common_ray (a (p.symm i)) (a i) (b i)
            hpCross (hab i) r hr'
          rw [← hxa] at hh
          exact mem_of_superset hh fun _ h =>
            h.elim (fun h => mem_iUnion.mpr ⟨p.symm i,by rwa [hp]⟩)
              (fun h => mem_iUnion.mpr ⟨i,h⟩)
        · have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hs₀)
          have h1 : 0 < cross (a i) x := by
            rw [he]
            simpa only [cross_add_right,cross_smul_right,cross_self,mul_zero,zero_add] using
              mul_pos hs' (hab i)
          have h2 : 0 < cross x (b i) := by
            rw [he]
            simpa only [cross_add_left,cross_smul_left,cross_self,mul_zero,add_zero] using
              mul_pos hr' (hab i)
          have hInt := strict_cross_mem_interior_cone _ _ _ (hab i) h1 h2
          exact mem_of_superset (mem_interior_iff_mem_nhds.mp hInt) (subset_iUnion (fun j => positiveCone (a j) (b j)) i)
    exact inter_mem (isClosed_singleton.isOpen_compl.mem_nhds hx.1) hNear
  have hConnected : IsPreconnected X :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) (0 : ℂ)).isPreconnected
  have hOpenC : IsOpen (X ∩ Tᶜ) := isClosed_singleton.isOpen_compl.inter hClosed.isOpen_compl
  have hPartition : X ⊆ (X ∩ T) ∪ (X ∩ Tᶜ) := by
    intro x hx
    by_cases h : x ∈ T
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hx,h⟩
  obtain ⟨i⟩ := ‹Nonempty α›
  have hNonzero : a i ≠ 0 := by
    intro he
    simpa [he] using hab i
  have hi : a i ∈ T := mem_iUnion.mpr ⟨i,1,0,zero_le_one,le_rfl,by simp⟩
  apply eq_univ_of_forall
  intro x
  by_contra! h
  have hx : x ∈ X := by
    intro hx₀
    apply h
    have hx' : x = 0 := hx₀
    refine mem_iUnion.mpr ⟨i,0,0,le_rfl,le_rfl,?_⟩
    simp [hx']
  obtain ⟨v,_,hv,hv'⟩ := hConnected (X ∩ T) (X ∩ Tᶜ) hOpen hOpenC hPartition
    ⟨a i,hNonzero,hNonzero,hi⟩ ⟨x,hx,hx,h⟩
  exact hv'.2 hv.2

theorem joined_disjoint_cone_angles_sum_two_pi {α : Type*} [Fintype α] [Nonempty α]
    (p : Equiv.Perm α) (a b : α → ℂ)
    (hab : ∀ j, 0 < cross (a j) (b j)) (hJoin : ∀ j, b j = a (p j))
    (hDisjoint : Pairwise (fun i j =>
      Disjoint (interior (positiveCone (a i) (b i))) (interior (positiveCone (a j) (b j))))) :
    ∑ j, angle (a j) (b j) = 2 * Real.pi :=
  finite_cone_angles_sum_two_pi a b hab (joined_positive_cones_cover p a b hab hJoin) hDisjoint

end WP.Geometry.ConeAnglePartitions

/-! The finite canonical corner germ and Poincaré angle in the literal
native projective Dirichlet polygon. Each transported corner uses one
ordinary SL representative of the actual effective projective element. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set Metric InnerProductGeometry
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.EuclideanConvexFan WP.Geometry.CornerCones WP.Geometry.CircularSectors
open WP.Geometry.CyclicBoundary

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ]

/-- The closed original center cell translated by the actual projective
deck map, expressed through its geometric inverse. -/
def nativeDirichletTile (a : Γ) : Set ℍ := {x | a⁻¹ • x ∈ nativeClosedDirichlet Γ}

omit [DiscreteTopology Γ] in
theorem native_mem_tile_iff_nearest (a : Γ) (z : ℍ) :
    z ∈ nativeDirichletTile a ↔
      ∀ b : Γ, dist z (a • UpperHalfPlane.I) ≤ dist z (b • UpperHalfPlane.I) := by
  have hDist (b : Γ) : dist (a⁻¹ • z) (b • UpperHalfPlane.I) =
      dist z ((a * b) • UpperHalfPlane.I) := by
    calc
      _ = dist (a • (a⁻¹ • z)) (a • (b • UpperHalfPlane.I)) :=
        ((isometry_smul ℍ (a : PSL2)).dist_eq _ _).symm
      _ = _ := by rw [smul_inv_smul,mul_smul]
  have hI : dist (a⁻¹ • z) UpperHalfPlane.I = dist z (a • UpperHalfPlane.I) := by
    simpa only [one_smul,mul_one] using hDist (1 : Γ)
  change (∀ b : Γ, dist (a⁻¹ • z) UpperHalfPlane.I ≤ dist (a⁻¹ • z) (b • UpperHalfPlane.I)) ↔ _
  constructor
  · intro h b
    have hh := h (a⁻¹ * b)
    rw [hI,hDist,← mul_assoc,mul_inv_cancel,one_mul] at hh
    exact hh
  · intro h b
    rw [hI,hDist]
    exact h (a * b)

/-- Distinct original projective tiles have disjoint true interiors. -/
theorem native_dirichlet_tile_interiors_disjoint (hTF : TorsionFree Γ) {a b : Γ} (h : a ≠ b) :
    Disjoint (interior (nativeDirichletTile a)) (interior (nativeDirichletTile b)) := by
  let o := UpperHalfPlane.I
  have hCenter : a • o ≠ b • o := by
    intro he
    have hf : (b⁻¹ * a) • o = o := by rw [mul_smul,he,inv_smul_smul]
    have hEq : b⁻¹ * a = 1 := by
      apply WP.V5.RootedHolonomy.eq_one_of_fixed_of_discrete_no_finite_order Γ _ _ _ hf
      intro v hv
      obtain ⟨n,hn,he⟩ := hv.exists_pow_eq_one
      exact hTF v n hn he
    exact h (inv_mul_eq_one.mp hEq).symm
  apply Set.disjoint_left.mpr
  intro z hza hzb
  have ha := (native_mem_tile_iff_nearest a z).mp (interior_subset hza) b
  have hb := (native_mem_tile_iff_nearest b z).mp (interior_subset hzb) a
  let F := kleinComparisonAffine (a • o) (b • o)
  have hz : F (klein z) = 0 := (dist_eq_iff_kleinDistanceForm_zero _ _ _).mp (le_antisymm ha hb)
  have hLin : F.contLinear ≠ 0 := by
    intro hZero
    have he := F.contLinear_map_vsub (klein (a • o)) (klein z)
    rw [hZero,hz] at he
    change 0 = F (klein (a • o)) - 0 at he
    have hVal : F (klein (a • o)) = 0 := by linarith
    have hzD := (dist_eq_iff_kleinDistanceForm_zero (a • o) (b • o) (a • o)).mpr hVal
    rw [dist_self] at hzD
    exact hCenter (dist_eq_zero.mp hzD.symm)
  have hWeak : ∀ x ∈ klein '' nativeDirichletTile a, F x ≤ 0 := by
    rintro _ ⟨x,hx,rfl⟩
    exact (dist_le_iff_klein_halfplane _ _ _).mp ((native_mem_tile_iff_nearest a x).mp hx b)
  have hZfront : klein z ∈ frontier (klein '' nativeDirichletTile a) :=
    supporting_zero_mem_frontier _ F hLin hWeak ⟨z,interior_subset hza,rfl⟩ hz
  have hKopen : IsOpenMap klein :=
    isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  have hZint : klein z ∈ interior (klein '' nativeDirichletTile a) :=
    interior_maximal (image_mono interior_subset) (hKopen _ isOpen_interior) ⟨z,hza,rfl⟩
  exact hZfront.2 hZint

variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "v" => nativeDirichletVertex F hModel hCenter
local notation "p" => orderedAffineVertex (nativeComparisonFamily F) (klein UpperHalfPlane.I) hCenter
local notation "cyclicNext" => finRotate N
local notation "cyclicPrev" => Equiv.symm (finRotate N)

def nativeTranslatedCornerRays (a : Γ) (i : Fin N) : ℂ × ℂ :=
  (klein (a • v (cyclicNext i)) - klein (a • v i),
   klein (a • v (cyclicPrev i)) - klein (a • v i))

private theorem nativeVertex_klein (i : Fin N) : klein (v i) = p i :=
  (nativeDirichletVertex_spec F hModel hCenter i).2

include hModel in
private theorem nativeVertex_norm (i : Fin N) : ‖p i‖ < 1 := by
  rw [← nativeVertex_klein F hModel hCenter i]
  exact klein_norm_lt_one _

private theorem actual_kleinAction_of_representative (a : Γ) (A : SL(2, ℝ))
    (hA : (QuotientGroup.mk A : PSL2) = a.val) (y : ℍ) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) (klein y) = klein (a • y) := by
  rw [kleinAction_klein]
  change klein (A • y) = klein ((a : PSL2) • y)
  rw [← hA, mk_smul]

include hCompact in
theorem nativeTranslatedCornerRays_cross_pos (a : Γ) (i : Fin N) :
    0 < cross (nativeTranslatedCornerRays F hModel hCenter a i).1
      (nativeTranslatedCornerRays F hModel hCenter a i).2 := by
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (a : PSL2)
  let M := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hMap (j : Fin N) : kleinAction M (p j) = klein (a • v j) := by
    rw [← nativeVertex_klein F hModel hCenter j]
    exact actual_kleinAction_of_representative a A hA (v j)
  have hn (j : Fin N) : ‖p j‖ ≤ 1 := (nativeVertex_norm F hModel hCenter j).le
  have hOrg := affine_corner_cross_pos (nativeComparisonFamily F) hCompact _ hCenter i
  have hdet : M.val.det = 1 := by simp [M]
  have hNew := (kleinAction_orient_sign_closed M (p i) (p (cyclicNext i)) (p (cyclicPrev i))
    (hn i) (hn _) (hn _)).1.mpr
    (by simpa only [hdet,one_pow,one_mul,orient] using hOrg)
  simpa only [orient,hMap,nativeTranslatedCornerRays] using hNew

include hCompact in
/-- The same actual local tile has exactly the positive cone of its
neighboring transported vertices at its genuine original corner. -/
theorem nativeTranslatedCorner_germ (a : Γ) (i : Fin N) :
    ∃ ε > 0, ball (klein (a • v i)) ε ⊆ ball (0 : ℂ) 1 ∧
    ∀ x ∈ ball (klein (a • v i)) ε,
      (x ∈ klein '' nativeDirichletTile a ↔
        x - klein (a • v i) ∈ positiveCone (nativeTranslatedCornerRays F hModel hCenter a i).1
          (nativeTranslatedCornerRays F hModel hCenter a i).2) := by
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (a : PSL2)
  let M := Matrix.SpecialLinearGroup.mapGL ℝ A
  obtain ⟨r,hr,hCorner⟩ := exists_affine_corner_radius (nativeComparisonFamily F)
    hCompact (klein UpperHalfPlane.I) hCenter i
  let U : Set ℍ := {w | klein (a⁻¹ • w) ∈ ball (p i) r}
  have hU : IsOpen U := isOpen_ball.preimage
    (continuous_klein.comp (continuous_const.smul continuous_id))
  have hCenterU : a • v i ∈ U := by
    change klein (a⁻¹ • (a • v i)) ∈ ball (p i) r
    rw [inv_smul_smul,nativeVertex_klein F hModel hCenter i]
    exact mem_ball_self hr
  have hKOpen : IsOpenMap klein :=
    isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  obtain ⟨ε,hε,hSmall⟩ := Metric.mem_nhds_iff.mp
    ((hKOpen U hU).mem_nhds ⟨a • v i,hCenterU,rfl⟩)
  refine ⟨ε,hε,?_,?_⟩
  · rintro x hx
    obtain ⟨w,_,rfl⟩ := hSmall hx
    simpa only [mem_ball,dist_zero_right] using klein_norm_lt_one w
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := hSmall hx
    let u : ℍ := a⁻¹ • w
    have huBall : klein u ∈ ball (p i) r := hw
    have hTile : klein w ∈ klein '' nativeDirichletTile a ↔ u ∈ nativeClosedDirichlet Γ := by
      constructor
      · rintro ⟨y,hy,he⟩
        have heq := klein_injective he
        subst y
        exact hy
      · intro hu
        exact ⟨w,hu,rfl⟩
    have hK : u ∈ nativeClosedDirichlet Γ ↔ klein u ∈ affineRegion (nativeComparisonFamily F) := by
      rw [← hModel]
      constructor
      · intro hu
        exact ⟨u,hu,rfl⟩
      · rintro ⟨y,hy,he⟩
        have heq := klein_injective he
        subst y
        exact hy
    have hLocal : klein u ∈ affineRegion (nativeComparisonFamily F) ↔
        klein u - p i ∈ positiveCone (p (cyclicNext i) - p i) (p (cyclicPrev i) - p i) := by
      constructor
      · intro hu
        have hh : klein u ∈ affineRegion (nativeComparisonFamily F) ∩ ball (p i) r := ⟨hu,huBall⟩
        rw [hCorner] at hh
        exact hh.1
      · intro hu
        have hh : klein u ∈ affineVertexCone (nativeComparisonFamily F) _ hCenter i ∩ ball (p i) r :=
          ⟨hu,huBall⟩
        rw [← hCorner] at hh
        exact hh.1
    have hMap (j : Fin N) : kleinAction M (p j) = klein (a • v j) := by
      rw [← nativeVertex_klein F hModel hCenter j]
      exact actual_kleinAction_of_representative a A hA (v j)
    have hMu : kleinAction M (klein u) = klein w := by
      rw [actual_kleinAction_of_representative a A hA u]
      exact congrArg klein (smul_inv_smul a w)
    have hCones := kleinAction_cone_iff M (p i) (p (cyclicNext i)) (p (cyclicPrev i)) (klein u)
      (nativeVertex_norm F hModel hCenter i) (nativeVertex_norm F hModel hCenter _).le
      (nativeVertex_norm F hModel hCenter _).le (klein_norm_lt_one u).le
    rw [hMu, hMap i, hMap (cyclicNext i), hMap (cyclicPrev i)] at hCones
    exact hTile.trans (hK.trans (hLocal.trans hCones.symm))

/-- The angle in the transported tangent plane is the actual Poincaré
corner angle of the very same ordered original vertex. -/
theorem nativeTranslatedCorner_angle_eq (a : Γ) (i : Fin N) :
    angle (closedKleinTangentMap (a • v i)
      (nativeTranslatedCornerRays F hModel hCenter a i).1)
      (closedKleinTangentMap (a • v i)
        (nativeTranslatedCornerRays F hModel hCenter a i).2) =
      poincarePolygonAngle v i := by
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (a : PSL2)
  let M := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hApoint : A • v i = a • v i := by
    change A • v i = (a : PSL2) • v i
    rw [← hA, mk_smul]
  have hMap (j : Fin N) : kleinAction M (klein (v j)) = klein (a • v j) :=
    actual_kleinAction_of_representative a A hA (v j)
  have hc := canonicalKleinAngle_smul A (v i) (klein (v (cyclicNext i))) (klein (v (cyclicPrev i)))
    (klein_norm_lt_one _).le (klein_norm_lt_one _).le
  rw [hApoint, hMap (cyclicNext i), hMap (cyclicPrev i)] at hc
  calc
    _ = canonicalKleinAngle (a • v i) (klein (a • v (cyclicNext i)))
        (klein (a • v (cyclicPrev i))) := (canonicalKleinAngle_eq _ _ _).symm
    _ = canonicalKleinAngle (v i) (klein (v (cyclicNext i))) (klein (v (cyclicPrev i))) := hc
    _ = poincarePolygonAngle v i := canonicalKleinAngle_swap _ _ _

end WP.V5.Stage1.CoherentLift

/-! The genuine original corner angles in a vertex cycle add to a full
turn. Only the actual cyclic sequence is used, with no assertion about
the whole projected vertex fiber needed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set Metric InnerProductGeometry
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.EuclideanConvexFan WP.Geometry.CornerCones WP.Geometry.CircularSectors
open WP.Geometry.ConeAnglePartitions

private theorem finRotate_advance_cases {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (finRotate m j).val = j.val + 1 ∨ (finRotate m j).val = 0 ∧ j.val + 1 = m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  by_cases hj : j = Fin.last k
  · subst j
    exact Or.inr ⟨by rw [finRotate_last]; rfl,by simp⟩
  · exact Or.inl (coe_finRotate_of_ne_last hj)

theorem permutation_cycle_iterates_injective {α : Type*} [Fintype α] [DecidableEq α]
    (ν : Equiv.Perm α) (i : α) :
    Function.Injective (fun j : Fin (orderOf (Equiv.Perm.cycleOf ν i)) => (ν ^ j.val) i) := by
  classical
  intro j k h
  by_cases hFixed : ν i = i
  · have hOne : orderOf (Equiv.Perm.cycleOf ν i) = 1 := by
      rw [(Equiv.Perm.cycleOf_eq_one_iff ν).mpr hFixed,orderOf_one]
    apply Fin.ext
    have hj : j.val < 1 := lt_of_lt_of_eq j.isLt hOne
    have hk : k.val < 1 := lt_of_lt_of_eq k.isLt hOne
    omega
  · have hLen := (Equiv.Perm.isCycle_cycleOf ν hFixed).orderOf
    have hj : (j.val : ℤ) < ((Equiv.Perm.cycleOf ν i).support.card : ℤ) := by
      exact_mod_cast (by simpa only [hLen] using j.isLt)
    have hk : (k.val : ℤ) < ((Equiv.Perm.cycleOf ν i).support.card : ℤ) := by
      exact_mod_cast (by simpa only [hLen] using k.isLt)
    have hh := (Equiv.Perm.zpow_eq_zpow_on_iff ν (m := (j.val : ℤ))
      (n := (k.val : ℤ)) hFixed).mp (by simpa only [zpow_natCast] using h)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hj,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) hk] at hh
    apply Fin.ext
    exact_mod_cast hh

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "v" => nativeDirichletVertex F hModel hCenter
local notation "sideLabel" => nativeDirichletCyclicLabel F hCompact hCenter
local notation "ν" => nativeDirichletVertexCycle hTF F hModel hCompact hCenter
local notation "W" => nativeDirichletVertexWord hTF F hModel hCompact hCenter
local notation "τ" => nativeDirichletCyclicPairing hTF F hModel hCompact hCenter
local notation "cyclicNext" => finRotate N
local notation "cyclicPrev" => Equiv.symm (finRotate N)

private theorem nativeDirichletVertex_injective : Function.Injective v := by
  intro i j h
  apply orderedAffineVertex_injective (nativeComparisonFamily F) (klein UpperHalfPlane.I) hCenter
  simpa only [(nativeDirichletVertex_spec F hModel hCenter i).2,
    (nativeDirichletVertex_spec F hModel hCenter j).2] using congrArg klein h

private theorem actual_corner_interior_of_true_germ
    {a : Γ} {i : Fin N} {ε : ℝ}
    (hG : ∀ x ∈ ball (klein (a • v i)) ε, x ∈ klein '' nativeDirichletTile a ↔
      x - klein (a • v i) ∈ positiveCone (nativeTranslatedCornerRays F hModel hCenter a i).1
        (nativeTranslatedCornerRays F hModel hCenter a i).2)
    (w : ℍ) (hw : klein w ∈ ball (klein (a • v i)) ε)
    (hDir : klein w - klein (a • v i) ∈ interior
      (positiveCone (nativeTranslatedCornerRays F hModel hCenter a i).1
        (nativeTranslatedCornerRays F hModel hCenter a i).2)) :
    w ∈ interior (nativeDirichletTile a) := by
  let U := ball (klein (a • v i)) ε ∩
    (fun x : ℂ => x - klein (a • v i)) ⁻¹' interior
      (positiveCone (nativeTranslatedCornerRays F hModel hCenter a i).1
        (nativeTranslatedCornerRays F hModel hCenter a i).2)
  have hOpen : IsOpen U := isOpen_ball.inter
    (isOpen_interior.preimage (continuous_id.sub continuous_const))
  have hSub : klein ⁻¹' U ⊆ nativeDirichletTile a := by
    intro z hz
    obtain ⟨p,hp,he⟩ := (hG (klein z) hz.1).mpr (interior_subset hz.2)
    have heq := klein_injective he
    subst p
    exact hp
  exact interior_maximal hSub (hOpen.preimage continuous_klein) ⟨hw,hDir⟩

include hTF hCompact in
private theorem true_translated_corner_cone_interiors_disjoint {a b : Γ} (hne : a ≠ b)
    {i j : Fin N} (hz : a • v i = b • v j) :
    Disjoint (interior (positiveCone (nativeTranslatedCornerRays F hModel hCenter a i).1
      (nativeTranslatedCornerRays F hModel hCenter a i).2))
      (interior (positiveCone (nativeTranslatedCornerRays F hModel hCenter b j).1
        (nativeTranslatedCornerRays F hModel hCenter b j).2)) := by
  obtain ⟨ε,hε,hA,hG⟩ := nativeTranslatedCorner_germ F hModel hCompact hCenter a i
  obtain ⟨δ,hδ,_,hH⟩ := nativeTranslatedCorner_germ F hModel hCompact hCenter b j
  apply Set.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨t,ht,hx⟩ := exists_positive_scaled_direction (klein (a • v i)) q
    (min ε δ) (lt_min hε hδ)
  let x := klein (a • v i) + t • q
  have hxA : x ∈ ball (klein (a • v i)) ε := ball_subset_ball (min_le_left _ _) hx
  have hxB : x ∈ ball (klein (b • v j)) δ := by
    rw [← hz]
    exact ball_subset_ball (min_le_right _ _) hx
  let w := kleinHomeomorph.symm ⟨x,hA hxA⟩
  have hw : klein w = x := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨x,hA hxA⟩)
  have hDir : klein w - klein (a • v i) = t • q := by rw [hw]; simp [x]
  have hDir' : klein w - klein (b • v j) = t • q := by rw [← hz,hDir]
  have hIntA := actual_corner_interior_of_true_germ F hModel hCenter hG w
    (hw.symm ▸ hxA) (hDir.symm ▸ positive_smul_mem_cone_interior _ _ _ t ht hq)
  have hIntB := actual_corner_interior_of_true_germ F hModel hCenter hH w
    (hw.symm ▸ hxB) (hDir'.symm ▸ positive_smul_mem_cone_interior _ _ _ t ht hq')
  exact Set.disjoint_left.mp (native_dirichlet_tile_interiors_disjoint hTF hne) hIntA hIntB

/-- The actual original Poincaré angles of a full projective vertex cycle
make exactly one turn. All intermediate corners are the original ones. -/
theorem nativeDirichletVertexCycle_sum_angles (i : Fin N) :
    (∑ j : Fin (orderOf (Equiv.Perm.cycleOf ν i)), poincarePolygonAngle v ((ν ^ j.val) i)) =
      2 * Real.pi := by
  classical
  let m := orderOf (Equiv.Perm.cycleOf ν i)
  have hm : 0 < m := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let J (j : Fin m) := (ν ^ j.val) i
  let T (j : Fin m) := (W i j.val)⁻¹
  let step := finRotate m
  let ray (j : Fin m) := nativeTranslatedCornerRays F hModel hCenter (T j) (J j)
  have hVInjective := nativeDirichletVertex_injective F hModel hCenter
  have hBase (j : Fin m) : T j • v (J j) = v i := by
    change (W i j.val)⁻¹ • v ((ν ^ j.val) i) = v i
    rw [← nativeDirichletVertexWord_action hTF F hModel hCompact hCenter i j.val,
      inv_smul_smul]
  have hWstep (j : Fin m) : W i (step j).val = W i (j.val + 1) := by
    rcases finRotate_advance_cases hm j with he | ⟨he,hLast⟩
    · change (step j).val = _ at he
      rw [he]
    · change (step j).val = 0 at he
      rw [he,hLast,nativeDirichletVertexWord]
      exact (nativeDirichletVertexWord_cycle_one hTF F hModel hCompact hCenter i).symm
  have hJstep (j : Fin m) : J (step j) = ν (J j) := by
    apply hVInjective
    change v ((ν ^ (step j).val) i) = v (ν ((ν ^ j.val) i))
    rw [← nativeDirichletVertexWord_action hTF F hModel hCompact hCenter i (step j).val,
      hWstep, nativeDirichletVertexWord_action hTF F hModel hCompact hCenter i (j.val + 1),
      pow_succ',Equiv.Perm.mul_apply]
  have hTstep (j : Fin m) : T (step j) = T j * sideLabel (J j) := by
    change (W i (step j).val)⁻¹ = (W i j.val)⁻¹ * sideLabel ((ν ^ j.val) i)
    rw [hWstep,nativeDirichletVertexWord,mul_inv_rev,inv_inv]
  have hJoin (j : Fin m) : (ray (step j)).2 = (ray j).1 := by
    have hPrev : cyclicPrev (J (step j)) = τ (J j) := by
      rw [hJstep]
      exact (finRotate N).symm_apply_apply _
    have hEnd : (sideLabel (J j))⁻¹ • v (cyclicNext (J j)) = v (τ (J j)) :=
      (nativeDirichletCyclic_endpoints_reverse hTF F hModel hCompact hCenter (J j)).2
    change klein (T (step j) • v (cyclicPrev (J (step j)))) - klein (T (step j) • v (J (step j))) =
      klein (T j • v (cyclicNext (J j))) - klein (T j • v (J j))
    rw [hBase,hBase,hPrev,hTstep,mul_smul,← hEnd,smul_inv_smul]
  have hTin : Function.Injective T := by
    intro j k he
    have hv : v (J j) = v (J k) := by
      have hh : T j • v (J j) = T j • v (J k) := (hBase j).trans (he.symm ▸ hBase k).symm
      exact (MulAction.injective (T j)) hh
    exact (permutation_cycle_iterates_injective ν i) (hVInjective hv)
  have hDisj : Pairwise (fun j k : Fin m =>
      Disjoint (interior (positiveCone (ray j).1 (ray j).2))
        (interior (positiveCone (ray k).1 (ray k).2))) :=
    fun j k hne => true_translated_corner_cone_interiors_disjoint hTF F hModel hCompact hCenter
      (fun he => hne (hTin he)) ((hBase j).trans (hBase k).symm)
  let e := closedKleinTangentEquiv (v i)
  have hCross (j : Fin m) : 0 < cross (e (ray j).1) (e (ray j).2) :=
    closedKleinTangentMap_cross_pos _ _ _
      (nativeTranslatedCornerRays_cross_pos F hModel hCompact hCenter (T j) (J j))
  have hJoin' (j : Fin m) : e (ray j).2 = e (ray (step.symm j)).1 := by
    have hh := hJoin (step.symm j)
    rw [step.apply_symm_apply] at hh
    exact congrArg e hh
  have hAngles := joined_disjoint_cone_angles_sum_two_pi step.symm
    (fun j => e (ray j).1) (fun j => e (ray j).2) hCross hJoin'
    (linearEquiv_cones_interiors_disjoint e (fun j => (ray j).1) (fun j => (ray j).2) hDisj)
  have he (j : Fin m) : angle (e (ray j).1) (e (ray j).2) = poincarePolygonAngle v (J j) := by
    have h := nativeTranslatedCorner_angle_eq F hModel hCenter (T j) (J j)
    rw [hBase j] at h
    exact h
  simpa only [he] using hAngles

end WP.V5.Stage1.CoherentLift

/-! Keep the actual inverse-Klein tangent and its orientation through a
homotopy to the identity within the upper half-plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped UpperHalfPlane Topology
open Set

namespace WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

/-- The determinant scale of the actual inverse-Klein differential in the
original upper-half-plane coordinates. -/
theorem native_closedKleinTangentMap_det (p : ℍ) (v w : ℂ) :
    cross (closedKleinTangentMap p v) (closedKleinTangentMap p w) =
      (kleinDenom p)^3 / (8 * p.im) * cross v w := by
  simp only [cross, closedKleinTangentMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hp : p.im ≠ 0 := p.im_pos.ne'
  field_simp
  simp only [kleinDenom]
  ring

theorem native_closedKleinTangentMap_det_pos (p : ℍ) {v w : ℂ} (h : 0 < cross v w) :
    0 < cross (closedKleinTangentMap p v) (closedKleinTangentMap p w) := by
  rw [native_closedKleinTangentMap_det]
  exact mul_pos (div_pos (pow_pos (kleinDenom_pos p) 3) (by positivity)) h

@[simp] theorem native_closedKleinTangentMap_I (v : ℂ) : closedKleinTangentMap UpperHalfPlane.I v = v := by
  apply Complex.ext <;> norm_num [closedKleinTangentMap, kleinDenom] <;> ring

private def nativeLinearChartBase (z : ℍ) (t : unitInterval) : ℍ :=
  ⟨⟨(t : ℝ) * z.re, (1 - (t : ℝ)) + (t : ℝ) * z.im⟩, by
    change 0 < 1 - (t : ℝ) + (t : ℝ) * z.im
    by_cases ht : (t : ℝ) = 0
    · simp [ht]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
        (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) z.im_pos)⟩

private theorem nativeLinearChartBase_zero (z : ℍ) : nativeLinearChartBase z 0 = UpperHalfPlane.I := by
  apply UpperHalfPlane.coe_injective
  apply Complex.ext <;> simp [nativeLinearChartBase]

private theorem nativeLinearChartBase_one (z : ℍ) : nativeLinearChartBase z 1 = z := by
  apply UpperHalfPlane.coe_injective
  apply Complex.ext <;> simp [nativeLinearChartBase]

private theorem continuous_nativeLinearChartBase :
    Continuous (fun q : unitInterval × ℍ => nativeLinearChartBase q.2 q.1) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  apply Complex.equivRealProdCLM.toHomeomorph.isEmbedding.continuous_iff.mpr
  have ht : Continuous (fun q : unitInterval × ℍ => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hx := ht.mul (UpperHalfPlane.continuous_re.comp (continuous_snd : Continuous (Prod.snd : unitInterval × ℍ → ℍ)))
  have hy : Continuous (fun q : unitInterval × ℍ => 1 - (q.1 : ℝ) + (q.1 : ℝ) * q.2.im) :=
    (continuous_const.sub ht).add (ht.mul (UpperHalfPlane.continuous_im.comp
      (continuous_snd : Continuous (Prod.snd : unitInterval × ℍ → ℍ))))
  exact hx.prodMk hy

private theorem continuous_native_closedKleinTangentMap_apply :
    Continuous (fun q : ℍ × ℂ => closedKleinTangentMap q.1 q.2) := by
  let x (q : ℍ × ℂ) := q.1.re
  let y (q : ℍ × ℂ) := q.1.im
  let a (q : ℍ × ℂ) := q.2.re
  let b (q : ℍ × ℂ) := q.2.im
  have hx : Continuous x := UpperHalfPlane.continuous_re.comp continuous_fst
  have hy : Continuous y := UpperHalfPlane.continuous_im.comp continuous_fst
  have ha : Continuous a := Complex.continuous_re.comp continuous_snd
  have hb : Continuous b := Complex.continuous_im.comp continuous_snd
  have hd : Continuous (fun q => x q ^ 2 + y q ^ 2 + 1) :=
    ((hx.pow 2).add (hy.pow 2)).add continuous_const
  apply Complex.equivRealProdCLM.toHomeomorph.isEmbedding.continuous_iff.mpr
  have hr := (hd.div_const 2).mul (ha.add (hx.mul hb))
  have hd' : Continuous (fun q => 4 * y q) := continuous_const.mul hy
  have hf : Continuous (fun q => 1 - x q ^ 2 + y q ^ 2) := (continuous_const.sub (hx.pow 2)).add (hy.pow 2)
  have hg : Continuous (fun q => 2 * x q) := continuous_const.mul hx
  have hi := (hd.div hd' (fun q => mul_ne_zero (by norm_num) q.1.im_pos.ne')).mul
    ((hf.mul hb).sub (hg.mul ha))
  exact hr.prodMk hi

/-- The same physical tangent is transported through the literal upper-plane
interpolation, with no change to its endpoint map. -/
def nativeKleinTangentHomotopy (t : unitInterval) (z : ℍ) (v : ℂ) : ℂ :=
  closedKleinTangentMap (nativeLinearChartBase z t) v

theorem continuous_nativeKleinTangentHomotopy :
    Continuous (fun q : unitInterval × ℍ × ℂ => nativeKleinTangentHomotopy q.1 q.2.1 q.2.2) := by
  have h : Continuous (fun q : unitInterval × ℍ × ℂ => (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hq : Continuous (fun q : unitInterval × ℍ × ℂ => q.2.2) :=
    continuous_snd.comp continuous_snd
  exact continuous_native_closedKleinTangentMap_apply.comp
    ((continuous_nativeLinearChartBase.comp h).prodMk hq)

@[simp] theorem nativeKleinTangentHomotopy_zero (z : ℍ) (v : ℂ) : nativeKleinTangentHomotopy 0 z v = v := by
  simp [nativeKleinTangentHomotopy, nativeLinearChartBase_zero]

@[simp] theorem nativeKleinTangentHomotopy_one (z : ℍ) (v : ℂ) :
    nativeKleinTangentHomotopy 1 z v = closedKleinTangentMap z v := by
  simp [nativeKleinTangentHomotopy, nativeLinearChartBase_one]

@[simp] theorem nativeKleinTangentHomotopy_neg (t : unitInterval) (z : ℍ) (v : ℂ) :
    nativeKleinTangentHomotopy t z (-v) = -nativeKleinTangentHomotopy t z v :=
  map_neg (closedKleinTangentMap (nativeLinearChartBase z t)) v

theorem nativeKleinTangentHomotopy_ne_zero (t : unitInterval) (z : ℍ) {v : ℂ} (hv : v ≠ 0) :
    nativeKleinTangentHomotopy t z v ≠ 0 := by
  intro h
  apply hv
  apply closedKleinTangentMap_injective (nativeLinearChartBase z t)
  rw [map_zero]
  exact h

theorem nativeKleinTangentHomotopy_det_pos (t : unitInterval) (z : ℍ) {v w : ℂ}
    (h : 0 < cross v w) :
    0 < cross (nativeKleinTangentHomotopy t z v) (nativeKleinTangentHomotopy t z w) :=
  native_closedKleinTangentMap_det_pos _ h

#print axioms native_closedKleinTangentMap_det
#print axioms continuous_nativeKleinTangentHomotopy
#print axioms nativeKleinTangentHomotopy_det_pos

end WP.V5.Stage1.CoherentLift

/-! The genuine original vertex-angle sum determines the central sign of
each cyclic linear word from its transported actual half-angle roots. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology InnerProductGeometry
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.EuclideanConvexFan

/-- The ordered real word's phase keeps its actual intermediate vertices. -/
theorem linear_vertex_word_half_phase {n : ℕ} (ν : Equiv.Perm (Fin n)) (L : Fin n → SL(2, ℝ))
    (v : Fin n → ℍ) (hMove : ∀ j, L j • v j = v (ν j)) (i : Fin n) (k : ℕ) :
    realMobiusHalfPhase (vertexOrderedWord ν L i k) (v i) =
      ∏ j : Fin k, realMobiusHalfPhase (L ((ν ^ j.val) i)) (v ((ν ^ j.val) i)) := by
  have hAction (r : ℕ) : vertexOrderedWord ν L i r • v i = v ((ν ^ r) i) := by
    induction r with
    | zero => simp [vertexOrderedWord]
    | succ r ih => rw [vertexOrderedWord_succ, mul_smul, ih, hMove, pow_succ', Equiv.Perm.mul_apply]
  induction k with
  | zero => simp [vertexOrderedWord]
  | succ k ih =>
    rw [vertexOrderedWord_succ, realMobiusHalfPhase_mul, hAction, ih, Fin.prod_univ_castSucc]
    exact mul_comm _ _

private theorem cycle_iterate_rotate_step {n : ℕ} (ν : Equiv.Perm (Fin n)) (i : Fin n) :
    let k := orderOf (Equiv.Perm.cycleOf ν i)
    ∀ j : Fin k, (ν ^ (finRotate k j).val) i = ν ((ν ^ j.val) i) := by
  classical
  let k := orderOf (Equiv.Perm.cycleOf ν i)
  change ∀ j : Fin k, (ν ^ (finRotate k j).val) i = ν ((ν ^ j.val) i)
  have hk : 0 < k := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
  have hClosed : (ν ^ k) i = i := calc
    _ = ((Equiv.Perm.cycleOf ν i) ^ k) i := (Equiv.Perm.cycleOf_pow_apply_self ν i k).symm
    _ = i := by rw [show (Equiv.Perm.cycleOf ν i) ^ k = 1 from pow_orderOf_eq_one _]; rfl
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hStep (j : Fin k) : (finRotate k j).val = j.val + 1 ∨
      (finRotate k j).val = 0 ∧ j.val + 1 = k := by
    revert j
    rw [hm]
    intro j
    by_cases hj : j = Fin.last m
    · subst j
      exact Or.inr ⟨by rw [finRotate_last]; rfl, by simp⟩
    · exact Or.inl (coe_finRotate_of_ne_last hj)
  intro j
  rcases hStep j with he | ⟨he, hj⟩
  · rw [he, pow_succ', Equiv.Perm.mul_apply]
  · calc
      (ν ^ (finRotate k j).val) i = i := by rw [he, pow_zero, Equiv.Perm.one_apply]
      _ = (ν ^ k) i := hClosed.symm
      _ = (ν ^ (j.val + 1)) i := congrArg (fun m : ℕ => (ν ^ m) i) hj.symm
      _ = ν ((ν ^ j.val) i) := by rw [pow_succ', Equiv.Perm.mul_apply]

/-- The actual phase product through a full cycle is the negative product
of its local signs once the genuine corner sum is known. -/
theorem linear_vertex_word_cycle_phase_of_angle_sum {n : ℕ} (ν : Equiv.Perm (Fin n))
    (L : Fin n → SL(2, ℝ)) (v : Fin n → ℍ) (hMove : ∀ j, L j • v j = v (ν j))
    (U s : Fin n → ℂ) (θ : Fin n → ℝ) (hU : ∀ j, U j ≠ 0)
    (hCorner : ∀ j, realMobiusHalfPhase (L j) (v j) * U j =
      s j * Complex.exp ((↑(θ (ν j) / 2) : ℂ) * Complex.I) * U (ν j))
    (i : Fin n) (hAngle : ∑ j : Fin (orderOf (Equiv.Perm.cycleOf ν i)), θ ((ν ^ j.val) i) = 2 * Real.pi) :
    realMobiusHalfPhase (vertexOrderedWord ν L i (orderOf (Equiv.Perm.cycleOf ν i))) (v i) =
      -(∏ j : Fin (orderOf (Equiv.Perm.cycleOf ν i)), s ((ν ^ j.val) i)) := by
  classical
  let k := orderOf (Equiv.Perm.cycleOf ν i)
  let J (j : Fin k) := (ν ^ j.val) i
  let ρ := finRotate k
  have hStep (j : Fin k) : J (ρ j) = ν (J j) := cycle_iterate_rotate_step ν i j
  have hUstep : (∏ j, U (ν (J j))) = ∏ j, U (J j) := by
    simp_rw [← hStep]
    exact Equiv.prod_comp ρ (fun j => U (J j))
  have hTheta : (∑ j, θ (ν (J j))) = 2 * Real.pi := by
    simp_rw [← hStep]
    exact (Equiv.sum_comp ρ (fun j => θ (J j))).trans hAngle
  have hExp : (∏ j, Complex.exp ((↑(θ (ν (J j)) / 2) : ℂ) * Complex.I)) = -1 := by
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, hTheta,
      show 2 * Real.pi / 2 = Real.pi by ring, Complex.exp_pi_mul_I]
  rw [linear_vertex_word_half_phase ν L v hMove]
  change (∏ j, realMobiusHalfPhase (L (J j)) (v (J j))) = -(∏ j, s (J j))
  have hTerm (j : Fin k) : realMobiusHalfPhase (L (J j)) (v (J j)) =
    s (J j) * Complex.exp ((↑(θ (ν (J j)) / 2) : ℂ) * Complex.I) * U (ν (J j)) / U (J j) :=
    (eq_div_iff (hU (J j))).mpr (hCorner (J j))
  simp_rw [hTerm]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hExp, hUstep,
    mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr fun j _ => hU (J j)), mul_neg_one]

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "v" => nativeDirichletVertex F hModel hCenter
local notation "a" => nativeDirichletCyclicLabel F hCompact hCenter
local notation "ν" => nativeDirichletVertexCycle hTF F hModel hCompact hCenter

private theorem positive_div_im_of_cross {x y : ℂ} (hx : x ≠ 0) (h : 0 < cross x y) :
    0 < (y / x).im := by
  rw [Complex.div_im, ← sub_div, mul_comm y.im x.re, mul_comm y.re x.im]
  exact div_pos h (Complex.normSq_pos.mpr hx)

include hCompact in
set_option maxHeartbeats 450000 in
/-- The positive principal argument of the actual reverse-incoming over
outgoing physical tangent is the original Poincaré corner angle. -/
theorem nativeDirichlet_corner_arg_eq_poincare_angle (i : Fin N) :
    let ρ := finRotate N
    let outgoing := closedKleinTangentMap (v i) (klein (v (ρ i)) - klein (v i))
    let reverseIncoming := closedKleinTangentMap (v i) (klein (v (ρ.symm i)) - klein (v i))
    (reverseIncoming / outgoing).arg = poincarePolygonAngle v i := by
  let ρ := finRotate N
  let x := klein (v (ρ i)) - klein (v i)
  let y := klein (v (ρ.symm i)) - klein (v i)
  let L := closedKleinTangentMap (v i)
  have hCross : 0 < cross (L x) (L y) := native_closedKleinTangentMap_det_pos _ (by
    simpa only [nativeTranslatedCornerRays, one_smul] using
      nativeTranslatedCornerRays_cross_pos F hModel hCompact hCenter (1 : Γ) i)
  have hx : L x ≠ 0 := fun hx => by rw [hx, cross_zero_left] at hCross; exact hCross.false
  have hy : L y ≠ 0 := fun hy => by rw [hy, cross_zero_right] at hCross; exact hCross.false
  have him : 0 < (L y / L x).im := positive_div_im_of_cross hx hCross
  change (L y / L x).arg = canonicalKleinAngle (v i) (klein (v (ρ.symm i))) (klein (v (ρ i)))
  rw [canonicalKleinAngle_eq, Complex.angle_eq_abs_arg hy hx, abs_of_nonneg (Complex.arg_nonneg_iff.mpr him.le)]

/-- Original linear vertex-cycle sign with the real Poincaré corner angle
sum, on the same exact projective polygon and its original vertices. -/
theorem nativeDirichletLinearVertexCycle_phase_from_corners
    (L : Fin N → SL(2, ℝ)) (hL : ∀ i, (QuotientGroup.mk (L i) : PSL2) = ((a i)⁻¹ : Γ).val)
    (U s : Fin N → ℂ) (hU : ∀ i, U i ≠ 0)
    (hCorner : ∀ i, realMobiusHalfPhase (L i) (v i) * U i = s i *
      Complex.exp ((↑(poincarePolygonAngle v (ν i) / 2) : ℂ) * Complex.I) * U (ν i))
    (i : Fin N) :
    realMobiusHalfPhase (vertexOrderedWord ν L i (orderOf (Equiv.Perm.cycleOf ν i))) (v i) =
      -(∏ j : Fin (orderOf (Equiv.Perm.cycleOf ν i)), s ((ν ^ j.val) i)) := by
  have hMove (j : Fin N) : L j • v j = v (ν j) := by
    rw [← mk_smul, hL]
    exact nativeDirichletVertexCycle_action hTF F hModel hCompact hCenter j
  exact linear_vertex_word_cycle_phase_of_angle_sum ν L v hMove U s (poincarePolygonAngle v) hU hCorner i
    (nativeDirichletVertexCycle_sum_angles hTF F hModel hCompact hCenter i)

#print axioms nativeDirichletLinearVertexCycle_phase_from_corners

end WP.V5.Stage1.CoherentLift
