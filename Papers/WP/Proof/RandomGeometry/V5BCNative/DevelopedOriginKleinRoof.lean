import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinAtlasGluing
import Papers.WP.Proof.Geometry.LocallyConcave

/-! The genuine original decorated roof is a globally concave function on
the same Klein disk, obtained by gluing the actual atlas planes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Metric Filter
open scoped Topology MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry

/-- The original roof value is the affine value on a containing actual tile.
The gluing theorem proves its independence of the selected lift. -/
def finiteOriginKleinRoof (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (q : ℂ) : ℝ := by
  classical
  exact if h : q ∈ ball (0:ℂ) 1 then
    finiteOriginKleinAtlasPlane t R (Classical.choose (finiteOriginKleinAtlasTiles_cover t R q h)) q
  else 0

theorem finiteOriginKleinRoof_eq_plane_all (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (a : Vertex (.inl t.val) × R.cusps.lift.group)
    (q : ℂ) (hq : q ∈ finiteOriginKleinAtlasTile t R a) :
    finiteOriginKleinRoof t R q = finiteOriginKleinAtlasPlane t R a q := by
  have h : q ∈ ball (0:ℂ) 1 := hq.1
  rw [finiteOriginKleinRoof,dite_eq_left h]
  exact finiteOriginKleinAtlasPlanes_agree_all t R _ _ _ (Classical.choose_spec
    (finiteOriginKleinAtlasTiles_cover t R q h)) hq

theorem finiteOriginKleinAtlasPlane_continuous (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) :
    Continuous (finiteOriginKleinAtlasPlane t R a) :=
  kleinTrianglePlane_continuous _ _ _ _ _ _

theorem finiteOriginKleinAtlasPlane_concaveOn (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) {U : Set ℂ} (hU : Convex ℝ U) :
    ConcaveOn ℝ U (finiteOriginKleinAtlasPlane t R a) := by
  refine ⟨hU,fun x _ y _ s u _ _ he => ?_⟩
  unfold finiteOriginKleinAtlasPlane finiteOriginKleinTilePlane
  rw [kleinTrianglePlane_combo _ _ _ _ _ _ _ _ _ _ he]
  rfl

/-- Near each finite point in the original disk, the roof is the minimum
of one or two genuine atlas planes. -/
theorem finiteOriginKleinRoof_eq_local_min_all (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (q : ℂ) (hq : q ∈ ball (0:ℂ) 1) :
    ∃ r > 0, ∃ a b : Vertex (.inl t.val) × R.cusps.lift.group,
      EqOn (finiteOriginKleinRoof t R)
        (fun p => min (finiteOriginKleinAtlasPlane t R a p) (finiteOriginKleinAtlasPlane t R b p))
        (ball (0:ℂ) 1 ∩ ball q r) := by
  obtain ⟨a,ha⟩ := finiteOriginKleinAtlasTiles_cover t R q hq
  rcases finiteOriginKleinAtlasTile_interior_or_side t R a ha with hInt | ⟨j,hSide⟩
  · obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hInt)
    refine ⟨r,hr,a,a,fun p hp => ?_⟩
    change finiteOriginKleinRoof t R p = min (finiteOriginKleinAtlasPlane t R a p)
      (finiteOriginKleinAtlasPlane t R a p)
    rw [min_self,finiteOriginKleinRoof_eq_plane_all t R a p (hBall hp.2)]
  · obtain ⟨b,k,h₀,h₁,hOrder⟩ := actual_finiteAtlas_klein_side_partner_all t R a j
    obtain ⟨r,hr,hLocal⟩ := finiteOriginKleinAtlasTile_side_neighborhood t R a b j k h₀ h₁ ha hSide
    refine ⟨r,hr,a,b,fun p hp => ?_⟩
    change finiteOriginKleinRoof t R p = min (finiteOriginKleinAtlasPlane t R a p)
      (finiteOriginKleinAtlasPlane t R b p)
    have hor := hOrder p hp.1
    have hcell := hLocal p hp.2 hp.1
    rcases le_total 0 (orient (finiteOriginKleinTileCorner t R a j)
      (finiteOriginKleinTileCorner t R a (j+1)) p) with h | h
    · rw [min_eq_left (hor.1 h),finiteOriginKleinRoof_eq_plane_all t R a p (hcell.1.mpr h)]
    · rw [min_eq_right (hor.2 h),finiteOriginKleinRoof_eq_plane_all t R b p (hcell.2.mpr h)]

/-- Local concavity from the actual sides gives full concavity of the
original atlas roof, on precisely the original open Klein disk. -/
theorem finiteOriginKleinRoof_concaveOn_all (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    :
    ConcaveOn ℝ (ball (0:ℂ) 1) (finiteOriginKleinRoof t R) := by
  let U := ball (0:ℂ) 1
  let F := finiteOriginKleinRoof t R
  apply WP.Geometry.concaveOn_of_local_ball (convex_ball _ _)
  · intro q hq
    obtain ⟨r,hr,a,b,heq⟩ := finiteOriginKleinRoof_eq_local_min_all t R q hq
    let P := finiteOriginKleinAtlasPlane t R a
    let Q := finiteOriginKleinAtlasPlane t R b
    have hPQ : Continuous (fun p => min (P p) (Q p)) :=
      (finiteOriginKleinAtlasPlane_continuous t R a).min
        (finiteOriginKleinAtlasPlane_continuous t R b)
    have hBall : U ∩ ball q r ∈ 𝓝[U] q :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q hr))
    have hEq : (fun p => min (P p) (Q p)) =ᶠ[𝓝[U] q] F :=
      Filter.mem_of_superset hBall (fun p hp => (heq hp).symm)
    exact hPQ.continuousWithinAt.congr_of_eventuallyEq hEq.symm
      (heq ⟨hq,mem_ball_self hr⟩)
  · intro q hq
    obtain ⟨r,hr,a,b,heq⟩ := finiteOriginKleinRoof_eq_local_min_all t R q hq
    refine ⟨r,hr,?_⟩
    let V := U ∩ ball q r
    have hV : Convex ℝ V := (convex_ball _ _).inter (convex_ball _ _)
    have hP := finiteOriginKleinAtlasPlane_concaveOn t R a hV
    have hQ := finiteOriginKleinAtlasPlane_concaveOn t R b hV
    have hBoth := hP.inf hQ
    refine ⟨hV,fun x hx y hy s u hs hu hsu => ?_⟩
    have hxy := hV hx hy hs hu hsu
    rw [heq hx,heq hy,heq hxy]
    exact hBoth.2 hx hy hs hu hsu

theorem finiteOriginKleinRoof_eq_plane (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (hN : 2 ≤ t.val.1.numLeaves) (a : Vertex (.inl t.val) × R.cusps.lift.group)
    (q : ℂ) (hq : q ∈ finiteOriginKleinAtlasTile t R a) :
    finiteOriginKleinRoof t R q = finiteOriginKleinAtlasPlane t R a q :=
  finiteOriginKleinRoof_eq_plane_all t R a q hq

theorem finiteOriginKleinRoof_eq_local_min (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (hN : 2 ≤ t.val.1.numLeaves) (q : ℂ) (hq : q ∈ ball (0:ℂ) 1) :
    ∃ r > 0, ∃ a b : Vertex (.inl t.val) × R.cusps.lift.group,
      EqOn (finiteOriginKleinRoof t R)
        (fun p => min (finiteOriginKleinAtlasPlane t R a p) (finiteOriginKleinAtlasPlane t R b p))
        (ball (0:ℂ) 1 ∩ ball q r) :=
  finiteOriginKleinRoof_eq_local_min_all t R q hq

theorem finiteOriginKleinRoof_concaveOn (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (hN : 2 ≤ t.val.1.numLeaves) :
    ConcaveOn ℝ (ball (0:ℂ) 1) (finiteOriginKleinRoof t R) :=
  finiteOriginKleinRoof_concaveOn_all t R

end WP.V5.Brownian.BC
