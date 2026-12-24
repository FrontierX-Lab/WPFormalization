import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions

/-! Actual inward approximation in the ORIGINAL limiting geodesic metric.
No geodesicity of the approximating spaces or intrinsic-ball metric is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal
namespace WP.V5.MeasuredGeometry.CompactBallRestriction

/-- Ordinary radial geodesicity in the original ambient metric. This is
weaker than global geodesicity and is genuinely inherited by root balls. -/
def RootGeodesic (Y : PointedMeasured) : Prop :=
  ∀ x : Y, ∃ γ : Icc (0 : ℝ) (dist Y.root x) → Y,
    Isometry γ ∧ γ ⟨0,by simp⟩ = Y.root ∧ γ ⟨dist Y.root x,by simp⟩ = x

theorem geodesic_implies_rootGeodesic (Y : PointedMeasured) (hY : Geodesic Y) :
    RootGeodesic Y := fun x => hY Y.root x

theorem root_geodesic_inward_point (Y : PointedMeasured) (hY : RootGeodesic Y)
    (x : Y) (a : ℝ) (ha : 0 ≤ a) :
    ∃ y : Y, dist y Y.root ≤ a ∧ dist x y ≤ max 0 (dist x Y.root - a) := by
  by_cases hx : dist x Y.root ≤ a
  · exact ⟨x,hx,by simp only [dist_self]; exact le_max_left _ _⟩
  have hax : a < dist Y.root x := by simpa only [dist_comm] using lt_of_not_ge hx
  obtain ⟨γ,hγ,h0,hend⟩ := hY x
  let t : Icc (0 : ℝ) (dist Y.root x) := ⟨a,ha,hax.le⟩
  have hy : dist (γ t) Y.root = a := by
    rw [←h0,hγ.dist_eq]
    change |a - 0| = a
    rw [sub_zero,abs_of_nonneg ha]
  have hxy : dist x (γ t) = dist x Y.root - a := by
    have hd := hγ.dist_eq ⟨dist Y.root x, by simp⟩ t
    rw [hend] at hd
    change dist x (γ t) = |dist Y.root x - a| at hd
    rw [hd,abs_of_nonneg (sub_nonneg.mpr hax.le),dist_comm]
  refine ⟨γ t,hy.le,?_⟩
  rw [hxy]
  exact le_max_right _ _

theorem geodesic_inward_point (Y : PointedMeasured) (hY : Geodesic Y)
    (x : Y) (a : ℝ) (ha : 0 ≤ a) :
    ∃ y : Y, dist y Y.root ≤ a ∧ dist x y ≤ max 0 (dist x Y.root - a) :=
  root_geodesic_inward_point Y (geodesic_implies_rootGeodesic Y hY) x a ha

theorem rootGeodesic_closedBall (Y : PointedMeasured) (hY : RootGeodesic Y) (r : ℝ≥0) :
    RootGeodesic (closedBallSpace Y r) := by
  intro x
  obtain ⟨γ,hγ,h0,hend⟩ := hY x.val
  let γB : Icc (0 : ℝ) (dist Y.root x.val) → closedBall Y.root (r : ℝ) := fun t =>
    ⟨γ t,by
      have hd := hγ.dist_eq t ⟨0,by simp⟩
      rw [h0] at hd
      change dist (γ t) Y.root = |t.val - 0| at hd
      change dist (γ t) Y.root ≤ r
      rw [hd,sub_zero,abs_of_nonneg t.property.1]
      have hx : dist x.val Y.root ≤ (r : ℝ) := x.property
      exact t.property.2.trans (by simpa only [dist_comm] using hx)⟩
  refine ⟨γB,?_,?_,?_⟩
  · exact fun a b => hγ a b
  · apply Subtype.ext
    exact h0
  · apply Subtype.ext
    exact hend

end WP.V5.MeasuredGeometry.CompactBallRestriction
