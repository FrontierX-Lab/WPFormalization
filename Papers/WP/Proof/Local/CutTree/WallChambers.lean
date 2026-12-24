import Papers.WP.Proof.Local.CutTree.LiftedWallGeometry
import Papers.WP.Proof.Local.ClusterHulls.PlaneSeparation
import Papers.WP.Proof.Geometry.ActualFiniteCutKleinConvexity

/-! The actual chambers are determined by the strict sides of the true
lifted walls. This is the geometric basis of the native dual tree. -/

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.ClusterHulls WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicModel.FiniteCut

variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

def wallAffine (L : LiftedWall Gamma cut) : ℂ →ᴬ[ℝ] ℝ :=
  (exists_affine_of_isLine (native_lifted_wall_isLine Gamma cut L)).choose

def wallValue (L : LiftedWall Gamma cut) (z : ℍ) : ℝ :=
  wallAffine Gamma cut L (klein z)

theorem wallAffine_nondegenerate (L : LiftedWall Gamma cut) :
    (wallAffine Gamma cut L).contLinear ≠ 0 :=
  (exists_affine_of_isLine (native_lifted_wall_isLine Gamma cut L)).choose_spec.1

theorem wallValue_eq_zero_iff (L : LiftedWall Gamma cut) (z : ℍ) :
    wallValue Gamma cut L z = 0 ↔ z ∈ L.val :=
  (exists_affine_of_isLine (native_lifted_wall_isLine Gamma cut L)).choose_spec.2 z

theorem wallValue_continuous (L : LiftedWall Gamma cut) :
    Continuous (wallValue Gamma cut L) :=
  (wallAffine Gamma cut L).continuous.comp continuous_klein

theorem mem_cutOpen_iff_wallValue (z : ℍ) :
    z ∈ cutOpen Gamma cut ↔ ∀ L, wallValue Gamma cut L z ≠ 0 := by
  change z ∉ projection Gamma ⁻¹' downstairsCut Gamma cut ↔ _
  rw [preimage_downstairsCut_eq_liftedWalls, mem_iUnion]
  exact not_exists.trans (forall_congr' fun L => not_congr (wallValue_eq_zero_iff Gamma cut L z).symm)

theorem cutOpen_isOpen : IsOpen (cutOpen Gamma cut) := by
  unfold cutOpen
  rw [preimage_downstairsCut_eq_liftedWalls]
  exact ((native_lifted_walls_locallyFinite Gamma cut).isClosed_iUnion
    (native_lifted_wall_closed Gamma cut)).isOpen_compl

theorem componentRegion_eq_componentIn (c : Vertex Gamma cut) (z : CutPoint Gamma cut)
    (hzc : ConnectedComponents.mk z = c) :
    componentRegion Gamma cut c = connectedComponentIn (cutOpen Gamma cut) z.val := by
  rw [connectedComponentIn_eq_image z.property]
  ext x
  constructor
  · rintro ⟨hx,hxc⟩
    exact ⟨⟨x,hx⟩, ConnectedComponents.coe_eq_coe'.mp (hxc.trans hzc.symm),rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,(ConnectedComponents.coe_eq_coe'.mpr hy).trans hzc⟩

theorem componentRegion_isOpen (c : Vertex Gamma cut) :
    IsOpen (componentRegion Gamma cut c) := by
  obtain ⟨z,hz⟩ := ConnectedComponents.surjective_coe c
  rw [componentRegion_eq_componentIn Gamma cut c z hz]
  exact (cutOpen_isOpen Gamma cut).connectedComponentIn

theorem same_wall_sign_of_component (L : LiftedWall Gamma cut) (c : Vertex Gamma cut)
    {x y : ℍ} (hx : x ∈ componentRegion Gamma cut c) (hy : y ∈ componentRegion Gamma cut c) :
    (0 < wallValue Gamma cut L x ↔ 0 < wallValue Gamma cut L y) := by
  have hpre : IsPreconnected (componentRegion Gamma cut c) := by
    obtain ⟨z,hz⟩ := ConnectedComponents.surjective_coe c
    rw [componentRegion_eq_componentIn Gamma cut c z hz]
    exact isPreconnected_connectedComponentIn
  obtain h | h := same_strict_sign hpre _ (wallValue_continuous Gamma cut L).continuousOn
    (fun z hz => (mem_cutOpen_iff_wallValue Gamma cut z).mp hz.1 L) x y hx hy
  · exact iff_of_true h.1 h.2
  · exact iff_of_false h.1.not_gt h.2.not_gt

/-- The original straight segment in the Klein chart stays in the actual
component whenever both endpoints have the same strict sign at all walls. -/
theorem component_eq_of_wallSigns (x y : CutPoint Gamma cut)
    (hs : ∀ L, (0 < wallValue Gamma cut L x.val ↔ 0 < wallValue Gamma cut L y.val)) :
    ConnectedComponents.mk x = ConnectedComponents.mk y := by
  let q (t : Icc (0 : ℝ) 1) := kleinSegment x.val y.val t
  have hQ : Continuous q := (continuous_kleinSegment x.val).comp
    (continuous_const.prodMk continuous_id)
  have hOn (t : Icc (0 : ℝ) 1) : q t ∈ cutOpen Gamma cut := by
    apply (mem_cutOpen_iff_wallValue Gamma cut (q t)).mpr
    intro L he
    have hx := (mem_cutOpen_iff_wallValue Gamma cut x.val).mp x.property L
    have hy := (mem_cutOpen_iff_wallValue Gamma cut y.val).mp y.property L
    have hblend : wallValue Gamma cut L (q t) =
        (1 - t.val) * wallValue Gamma cut L x.val + t.val * wallValue Gamma cut L y.val := by
      dsimp only [wallValue,q]
      rw [klein_kleinSegment]
      have hLine : (1 - t.val) • klein x.val + t.val • klein y.val =
          AffineMap.lineMap (klein x.val) (klein y.val) t.val :=
        (AffineMap.lineMap_apply_module _ _ _).symm
      rw [hLine, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
    rw [hblend] at he
    by_cases hp : 0 < wallValue Gamma cut L x.val
    · have hpos := weighted_pos _ _ _ _ hp ((hs L).mp hp)
        (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
      linarith
    · have hn := lt_of_le_of_ne (le_of_not_gt hp) hx
      have hm := lt_of_le_of_ne (le_of_not_gt ((hs L).not.mp hp)) hy
      have hpos := weighted_pos _ _ _ _ (neg_pos.mpr hn) (neg_pos.mpr hm)
        (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
      linarith
  let f (t : Icc (0 : ℝ) 1) : CutPoint Gamma cut := ⟨q t,hOn t⟩
  have hf := hQ.subtype_mk hOn
  have hLeft : f ⟨0,by norm_num⟩ = x := Subtype.ext (kleinSegment_zero _ _)
  have hRight : f ⟨1,by norm_num⟩ = y := Subtype.ext (kleinSegment_one _ _)
  apply ConnectedComponents.coe_eq_coe'.mpr
  exact (isPreconnected_range hf).subset_connectedComponent ⟨_,hRight⟩ ⟨_,hLeft⟩

/-- An actual chamber containing a prescribed sign has its closure in the
corresponding weak geometric halfspace. -/
theorem closure_component_wallValue_nonneg (L : LiftedWall Gamma cut) (c : Vertex Gamma cut)
    {x : ℍ} (hx : x ∈ componentRegion Gamma cut c) (hpos : 0 < wallValue Gamma cut L x) :
    closure (componentRegion Gamma cut c) ⊆ {y | 0 ≤ wallValue Gamma cut L y} := by
  apply closure_minimal _ (isClosed_le continuous_const (wallValue_continuous Gamma cut L))
  exact fun y hy => ((same_wall_sign_of_component Gamma cut L c hx hy).mp hpos).le

theorem closure_component_wallValue_nonpos (L : LiftedWall Gamma cut) (c : Vertex Gamma cut)
    {x : ℍ} (hx : x ∈ componentRegion Gamma cut c) (hneg : wallValue Gamma cut L x < 0) :
    closure (componentRegion Gamma cut c) ⊆ {y | wallValue Gamma cut L y ≤ 0} := by
  apply closure_minimal _ (isClosed_le (wallValue_continuous Gamma cut L) continuous_const)
  exact fun y hy => le_of_not_gt ((same_wall_sign_of_component Gamma cut L c hx hy).not.mp hneg.not_gt)

end WP.V5.Local.CutTree
