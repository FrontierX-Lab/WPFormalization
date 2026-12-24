import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualCleanEdgeBand
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualKleinRibbonSheet

/-! An interior edge point has a genuine clean local chart in any fixed
original edge lift. In this chart every actual graph point lies on the
same original affine Klein line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

/-- A single lifted interior point has a projection-injective ball and
an ambient neighborhood meeting only that actual edge segment. -/
theorem exists_clean_actual_edge_sheet {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (e : N.Edge)
    (a : ℝ → ℍ) (ha : Isometry a)
    (hProj : ∀ t, OrbitSurface.projection Γ (a t) = N.curve e t)
    (t : ℝ) (ht : t ∈ Ioo (N.start e) (N.finish e)) :
    ∃ (U : Set (OrbitSurface Γ)) (ε : ℝ), IsOpen U ∧ N.curve e t ∈ U ∧ 0 < ε ∧
      InjOn (OrbitSurface.projection Γ) (ball (a t) ε) ∧
      ∀ z ∈ ball (a t) ε, OrbitSurface.projection Γ z ∈ U → OrbitSurface.projection Γ z ∈ N.support →
        ∃ s ∈ Ioo (N.start e) (N.finish e), z = a s := by
  obtain ⟨ε,hε,hLocal⟩ := OrbitSurface.exists_ball_projection_isometry Γ (a t)
  let w := min (ε/2) (min ((t-N.start e)/2) ((N.finish e-t)/2))
  have hw : 0 < w := lt_min (half_pos hε)
    (lt_min (half_pos (sub_pos.mpr ht.1)) (half_pos (sub_pos.mpr ht.2)))
  have hwe : w < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let lo := t - w
  let hi := t + w
  have hlo : N.start e < lo := by
    have hW := (min_le_right (ε/2) (min ((t-N.start e)/2) ((N.finish e-t)/2))).trans
      (min_le_left ((t-N.start e)/2) ((N.finish e-t)/2))
    linarith only [ht.1,hW]
  have hih : hi < N.finish e := by
    have hW := (min_le_right (ε/2) (min ((t-N.start e)/2) ((N.finish e-t)/2))).trans
      (min_le_right ((t-N.start e)/2) ((N.finish e-t)/2))
    linarith only [ht.2,hW]
  have htI : t ∈ Ioo lo hi := ⟨sub_lt_self _ hw,lt_add_of_pos_right _ hw⟩
  obtain ⟨U,hU,hUS,hSU⟩ := exists_open_edge_interval_isolation N e lo hi hlo hih
  have hInj : InjOn (OrbitSurface.projection Γ) (ball (a t) ε) := by
    intro z hz y hy he
    let f : ball (a t) ε → OrbitSurface Γ := fun p => OrbitSurface.projection Γ p.val
    have he' : f ⟨z,hz⟩ = f ⟨y,hy⟩ := he
    exact congrArg Subtype.val (hLocal.injective he')
  refine ⟨U,ε,hU,hUS (mem_image_of_mem _ htI),hε,hInj,?_⟩
  intro z hz hzU hzS
  obtain ⟨s,hs,hsEq⟩ := hSU ⟨hzU,hzS⟩
  have hsa : a s ∈ ball (a t) ε := by
    rw [mem_ball,ha.dist_eq,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hs.1,hwe],by linarith only [hs.2,hwe]⟩
  have he : OrbitSurface.projection Γ (a s) = OrbitSurface.projection Γ z :=
    (hProj s).trans hsEq
  exact ⟨s,⟨hlo.trans hs.1,hs.2.trans hih⟩,(hInj hsa hz he).symm⟩

end WP.V5.Stage1.GeodesicNeighborhood
