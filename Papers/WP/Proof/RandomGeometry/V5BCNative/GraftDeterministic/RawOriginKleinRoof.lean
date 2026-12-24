import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginKleinLocal
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginKleinRootBound
import Papers.WP.Proof.Geometry.LocallyConcave

/-! A genuine covering graft atlas with correctly ordered neighboring
planes has a concave decorated function on the whole open Klein disk. -/
noncomputable section
open Set Metric Filter
open scoped Topology MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common CanonicalGraftAtlas StarPrefixCarrier VertexRoot DecorationPath WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.Geometry.EuclideanConvexFan

def graftOriginAtlasPlane (g : GraftedData) (a : GraftAtlasTileIndex g) : ℂ → ℝ :=
  graftOriginKleinPlane g a.1 (graftKleinChart g a)

/-- At every real side the adjacent actual atlas plane is lower on its
own side. At a folded cusp the two coplanar partners are permitted. -/
def GraftOriginSideOrder (g : GraftedData) : Prop :=
  ∀ (a : GraftAtlasTileIndex g) (j : Fin 3), ∃ (b : GraftAtlasTileIndex g) (k : Fin 3),
    let G := graftKleinAtlasCorner g a
    let H := graftKleinAtlasCorner g b
    G j = H (k+1) ∧ G (j+1) = H k ∧
    ∀ q ∈ ball (0 : ℂ) 1,
      (0 ≤ orient (G j) (G (j+1)) q → graftOriginAtlasPlane g a q ≤ graftOriginAtlasPlane g b q) ∧
      (orient (G j) (G (j+1)) q ≤ 0 → graftOriginAtlasPlane g b q ≤ graftOriginAtlasPlane g a q)

private theorem subset_closure_graftKleinAtlasTile_interior (g : GraftedData)
    (a : GraftAtlasTileIndex g) :
    graftKleinAtlasTile g a ⊆ closure (interior (graftKleinAtlasTile g a)) := by
  have h : Convex ℝ (graftKleinAtlasTile g a) :=
    (convex_ball _ _).inter (convex_convexHull ℝ _)
  rw [h.closure_interior_eq_closure_of_nonempty_interior (graftKleinAtlasTile_interior_nonempty g a)]
  exact subset_closure

private theorem orient_continuous (a b : ℂ) : Continuous (orient a b) := by
  unfold orient cross
  fun_prop

/-- A true tile's interior excludes every other original atlas tile. -/
theorem graftKleinAtlasTile_eq_of_interior (g : GraftedData)
    (a b : GraftAtlasTileIndex g) (q : ℂ)
    (ha : q ∈ interior (graftKleinAtlasTile g a))
    (hb : q ∈ graftKleinAtlasTile g b) : a = b := by
  by_contra hne
  have hCl := subset_closure_graftKleinAtlasTile_interior g b hb
  obtain ⟨p,hA,hB⟩ := mem_closure_iff_nhds.mp hCl _
    (isOpen_interior.mem_nhds ha)
  exact Set.disjoint_left.mp (graftKleinAtlasTiles_interiors_disjoint g hne) hA hB

private theorem exists_off_seam_in_open {U : Set ℂ} (hU : IsOpen U) {p : ℂ} (hp : p ∈ U)
    (u v w : ℂ) (hW : orient u v w ≠ 0) : ∃ y ∈ U, orient u v y ≠ 0 := by
  by_cases h : orient u v p = 0
  · let path (s : ℝ) := (1-s) • p+s • w
    have hPath : Continuous path := by dsimp only [path]; fun_prop
    have hZero : path 0 = p := by simp [path]
    have hNear : path ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hPath.continuousAt (by simpa only [hZero] using hU.mem_nhds hp)
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hNear
    have hs : ε/2 ∈ ball (0 : ℝ) ε := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
      linarith only [hε]
    refine ⟨path (ε/2),hBall hs,?_⟩
    rw [show path (ε/2) = (1-ε/2) • p+(ε/2) • w from rfl,
      orient_combo _ _ _ _ _ _ (by ring),h,mul_zero,zero_add]
    exact mul_ne_zero (half_pos hε).ne' hW
  · exact ⟨p,hp,h⟩

/-- A side point belongs only to the original two attached tiles.
The interior-disjointness is applied off the seam in a genuine open set. -/
theorem graftKleinAtlasTiles_only_side_pair (g : GraftedData)
    (a b c : GraftAtlasTileIndex g) (j k : Fin 3)
    (h₀ : graftKleinAtlasCorner g a j = graftKleinAtlasCorner g b (k+1))
    (h₁ : graftKleinAtlasCorner g a (j+1) = graftKleinAtlasCorner g b k)
    (q : ℂ) (hq : q ∈ graftKleinAtlasTile g a)
    (hSide : orient (graftKleinAtlasCorner g a j)
      (graftKleinAtlasCorner g a (j+1)) q = 0)
    (hc : q ∈ graftKleinAtlasTile g c) : c = a ∨ c = b := by
  let G := graftKleinAtlasCorner g a
  let s := orient (G j) (G (j+1))
  obtain ⟨ε,hε,hLocal⟩ := graftKleinAtlasTile_side_neighborhood g a b j k h₀ h₁ hq hSide
  let U := ball q ε ∩ interior (graftKleinAtlasTile g c)
  have hU : IsOpen U := isOpen_ball.inter isOpen_interior
  have hCl := subset_closure_graftKleinAtlasTile_interior g c hc
  obtain ⟨p,hpQ,hpC⟩ := mem_closure_iff_nhds.mp hCl (ball q ε) (ball_mem_nhds q hε)
  obtain ⟨y,hy,hyS⟩ := exists_off_seam_in_open hU (show p ∈ U from ⟨hpQ,hpC⟩)
    (G j) (G (j+1)) (G (j+2)) (graftKleinAtlasCorner_orient_pos g a j).ne'
  have hyQ : y ∈ ball q ε := hy.1
  have hyC : y ∈ interior (graftKleinAtlasTile g c) := hy.2
  have hyD : y ∈ ball (0 : ℂ) 1 := (interior_subset hyC).1
  have hCont : Continuous s := orient_continuous _ _
  have hbN : ball q ε ∩ ball (0 : ℂ) 1 ∈ 𝓝 y :=
    (isOpen_ball.inter isOpen_ball).mem_nhds ⟨hyQ,hyD⟩
  rcases lt_or_gt_of_ne hyS with hNeg | hPos
  · apply Or.inr
    have hn : {z | s z < 0} ∈ 𝓝 y := (isOpen_lt hCont continuous_const).mem_nhds hNeg
    have hyB : y ∈ interior (graftKleinAtlasTile g b) := by
      apply mem_interior_iff_mem_nhds.mpr
      apply Filter.mem_of_superset (inter_mem hbN hn)
      intro z hz
      have hs : s z < 0 := hz.2
      exact (hLocal z hz.1.1 hz.1.2).2.mpr hs.le
    exact (graftKleinAtlasTile_eq_of_interior g b c y hyB (interior_subset hyC)).symm
  · apply Or.inl
    have hn : {z | 0 < s z} ∈ 𝓝 y := (isOpen_lt continuous_const hCont).mem_nhds hPos
    have hyA : y ∈ interior (graftKleinAtlasTile g a) := by
      apply mem_interior_iff_mem_nhds.mpr
      apply Filter.mem_of_superset (inter_mem hbN hn)
      intro z hz
      have hs : 0 < s z := hz.2
      exact (hLocal z hz.1.1 hz.1.2).1.mpr hs.le
    exact (graftKleinAtlasTile_eq_of_interior g a c y hyA (interior_subset hyC)).symm

/-- The affine pieces associated to all original atlas lifts agree whenever
their finite cells meet at a point. -/
theorem graftOriginAtlasPlanes_agree_all (g : GraftedData) (hOrder : GraftOriginSideOrder g)
    (a c : GraftAtlasTileIndex g) (q : ℂ)
    (ha : q ∈ graftKleinAtlasTile g a) (hc : q ∈ graftKleinAtlasTile g c) :
    graftOriginAtlasPlane g a q = graftOriginAtlasPlane g c q := by
  rcases graftKleinAtlasTile_interior_or_side g a ha with hInt | ⟨j,hSide⟩
  · rw [graftKleinAtlasTile_eq_of_interior g a c q hInt hc]
  · obtain ⟨b,k,h₀,h₁,hCompare⟩ := hOrder a j
    rcases graftKleinAtlasTiles_only_side_pair g a b c j k h₀ h₁ q ha hSide hc with
      rfl | rfl
    · rfl
    · have he := hCompare q ha.1
      exact le_antisymm (he.1 hSide.ge) (he.2 hSide.le)

section Roof
variable (g : GraftedData)
  (hCover : ∀ q ∈ ball (0 : ℂ) 1, ∃ a : GraftAtlasTileIndex g, q ∈ graftKleinAtlasTile g a)
  (hOrder : GraftOriginSideOrder g)

/-- The original roof value is the affine value on a containing actual tile.
The gluing theorem proves its independence of the selected lift. -/
def graftOriginKleinRoof
    (q : ℂ) : ℝ := by
  classical
  exact if h : q ∈ ball (0 : ℂ) 1 then
    graftOriginAtlasPlane g (Classical.choose (hCover q h)) q
  else 0

include hOrder in
theorem graftOriginKleinRoof_eq_plane_all
    (a : GraftAtlasTileIndex g)
    (q : ℂ) (hq : q ∈ graftKleinAtlasTile g a) :
    graftOriginKleinRoof g hCover q = graftOriginAtlasPlane g a q := by
  have h : q ∈ ball (0 : ℂ) 1 := hq.1
  rw [graftOriginKleinRoof,dite_eq_left h]
  exact graftOriginAtlasPlanes_agree_all g hOrder _ _ _ (Classical.choose_spec
    (hCover q h)) hq

theorem graftOriginAtlasPlane_continuous
    (a : GraftAtlasTileIndex g) :
    Continuous (graftOriginAtlasPlane g a) :=
  kleinTrianglePlane_continuous _ _ _ _ _ _

theorem graftOriginAtlasPlane_concaveOn
    (a : GraftAtlasTileIndex g) {U : Set ℂ} (hU : Convex ℝ U) :
    ConcaveOn ℝ U (graftOriginAtlasPlane g a) := by
  refine ⟨hU,fun x _ y _ s u _ _ he => ?_⟩
  unfold graftOriginAtlasPlane graftOriginKleinPlane
  rw [kleinTrianglePlane_combo _ _ _ _ _ _ _ _ _ _ he]
  rfl

include hOrder in
/-- Near each finite point in the original disk, the roof is the minimum
of one or two genuine atlas planes. -/
theorem graftOriginKleinRoof_eq_local_min_all
    (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ∃ r > 0, ∃ a b : GraftAtlasTileIndex g,
      EqOn (graftOriginKleinRoof g hCover)
        (fun p => min (graftOriginAtlasPlane g a p) (graftOriginAtlasPlane g b p))
        (ball (0 : ℂ) 1 ∩ ball q r) := by
  obtain ⟨a,ha⟩ := hCover q hq
  rcases graftKleinAtlasTile_interior_or_side g a ha with hInt | ⟨j,hSide⟩
  · obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hInt)
    refine ⟨r,hr,a,a,fun p hp => ?_⟩
    change graftOriginKleinRoof g hCover p = min (graftOriginAtlasPlane g a p)
      (graftOriginAtlasPlane g a p)
    rw [min_self,graftOriginKleinRoof_eq_plane_all g hCover hOrder a p (hBall hp.2)]
  · obtain ⟨b,k,h₀,h₁,hCompare⟩ := hOrder a j
    obtain ⟨r,hr,hLocal⟩ := graftKleinAtlasTile_side_neighborhood g a b j k h₀ h₁ ha hSide
    refine ⟨r,hr,a,b,fun p hp => ?_⟩
    change graftOriginKleinRoof g hCover p = min (graftOriginAtlasPlane g a p)
      (graftOriginAtlasPlane g b p)
    have hor := hCompare p hp.1
    have hcell := hLocal p hp.2 hp.1
    rcases le_total 0 (orient (graftKleinAtlasCorner g a j)
      (graftKleinAtlasCorner g a (j+1)) p) with h | h
    · rw [min_eq_left (hor.1 h),graftOriginKleinRoof_eq_plane_all g hCover hOrder a p (hcell.1.mpr h)]
    · rw [min_eq_right (hor.2 h),graftOriginKleinRoof_eq_plane_all g hCover hOrder b p (hcell.2.mpr h)]

include hOrder in
/-- Local concavity from the actual sides gives full concavity of the
original atlas roof, on precisely the original open Klein disk. -/
theorem graftOriginKleinRoof_concaveOn_all :
    ConcaveOn ℝ (ball (0 : ℂ) 1) (graftOriginKleinRoof g hCover) := by
  let U := ball (0 : ℂ) 1
  let F := graftOriginKleinRoof g hCover
  apply WP.Geometry.concaveOn_of_local_ball (convex_ball _ _)
  · intro q hq
    obtain ⟨r,hr,a,b,heq⟩ := graftOriginKleinRoof_eq_local_min_all g hCover hOrder q hq
    let P := graftOriginAtlasPlane g a
    let Q := graftOriginAtlasPlane g b
    have hPQ : Continuous (fun p => min (P p) (Q p)) :=
      (graftOriginAtlasPlane_continuous g a).min
        (graftOriginAtlasPlane_continuous g b)
    have hBall : U ∩ ball q r ∈ 𝓝[U] q :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q hr))
    have hEq : (fun p => min (P p) (Q p)) =ᶠ[𝓝[U] q] F :=
      Filter.mem_of_superset hBall (fun p hp => (heq hp).symm)
    exact hPQ.continuousWithinAt.congr_of_eventuallyEq hEq.symm
      (heq ⟨hq,mem_ball_self hr⟩)
  · intro q hq
    obtain ⟨r,hr,a,b,heq⟩ := graftOriginKleinRoof_eq_local_min_all g hCover hOrder q hq
    refine ⟨r,hr,?_⟩
    let V := U ∩ ball q r
    have hV : Convex ℝ V := (convex_ball _ _).inter (convex_ball _ _)
    have hP := graftOriginAtlasPlane_concaveOn g a hV
    have hQ := graftOriginAtlasPlane_concaveOn g b hV
    have hBoth := hP.inf hQ
    refine ⟨hV,fun x hx y hy s u hs hu hsu => ?_⟩
    have hxy := hV hx hy hs hu hsu
    rw [heq hx,heq hy,heq hxy]
    exact hBoth.2 hx hy hs hu hsu

end Roof

private def graftOriginAtlasAffine (g : GraftedData)
    (a : GraftAtlasTileIndex g) : ℂ →ᵃ[ℝ] ℝ :=
  let P := graftOriginAtlasPlane g a
  (ContinuousAffineMap.const ℝ ℂ (P 0) +
    (P 1-P 0) • Complex.reCLM.toContinuousAffineMap +
    (P Complex.I-P 0) • Complex.imCLM.toContinuousAffineMap).toAffineMap

private theorem graftOriginAtlasAffine_apply (g : GraftedData) (a : GraftAtlasTileIndex g)
    (q : ℂ) :
    graftOriginAtlasAffine g a q = graftOriginAtlasPlane g a q := by
  let P := graftOriginAtlasPlane g a
  change P 0+(P 1-P 0)*q.re+(P Complex.I-P 0)*q.im = P q
  simp only [P,graftOriginAtlasPlane,graftOriginKleinPlane,kleinTrianglePlane,
    orient,cross,Complex.sub_re,Complex.sub_im,
    Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    div_eq_mul_inv]
  ring

set_option maxHeartbeats 1500000 in
/-- Each genuine atlas plane supports the global roof on the whole original open disk. -/
theorem graftOriginAtlasPlane_supports_roof_all (g : GraftedData)
    (hCover : ∀ q ∈ ball (0 : ℂ) 1, ∃ a : GraftAtlasTileIndex g, q ∈ graftKleinAtlasTile g a)
    (hOrder : GraftOriginSideOrder g)
    (a : GraftAtlasTileIndex g) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    graftOriginKleinRoof g hCover q ≤ graftOriginAtlasPlane g a q := by
  let P := graftOriginAtlasAffine g a
  obtain ⟨z,hz⟩ := graftKleinAtlasTile_interior_nonempty g a
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hzD : z ∈ ball (0 : ℂ) 1 := (interior_subset hz).1
  have hOn : EqOn (graftOriginKleinRoof g hCover) P (ball (0 : ℂ) 1 ∩ ball z r) := by
    intro w hw
    exact (graftOriginKleinRoof_eq_plane_all g hCover hOrder a w (hball hw.2)).trans
      (graftOriginAtlasAffine_apply g a w).symm
  have he := WP.Geometry.le_affine_of_concaveOn_of_eq_near
    (graftOriginKleinRoof_concaveOn_all g hCover hOrder) P hzD hr hOn q hq
  simpa only [P,graftOriginAtlasAffine_apply] using he

set_option maxHeartbeats 1500000 in
/-- The fixed marked tile plane bounds every translated original site
once the actual local seam order holds. -/
theorem graftOriginKleinWeight_le_marked_plane (g : GraftedData)
    (hP : ValidCode (patchCode g)) (hC : ∀ p, ValidCode (g.children p))
    (G : GraftMetricRegularity g) (hProper : ProperSpace (GraftedSurface g G))
    (hOrder : GraftOriginSideOrder g) (a : GraftOriginSite g) (B : SL(2, ℝ))
    (hB : (QuotientGroup.mk B : PSL2) = (a.2 : PSL2) * (canonicalGraftAtlas g).chart a.1.val.1) :
    graftOriginKleinWeight g a.1.val.1 B a.1.val.2 ≤
      graftOriginKleinPlane g (.inl g.mark.1) 1 (graftKleinCorner B a.1.val.2) := by
  let i := a.1.val.2
  let b : GraftAtlasTileIndex g := (a.1.val.1,a.2)
  let o : GraftAtlasTileIndex g := (.inl g.mark.1,1)
  let P := graftOriginAtlasPlane g o
  let Q := graftOriginAtlasPlane g b
  let S := {q | Q q ≤ P q}
  have hCover := graftKleinAtlasTile_cover_of_proper g G hProper
  have hS : IsClosed S := isClosed_le (graftOriginAtlasPlane_continuous g b)
    (graftOriginAtlasPlane_continuous g o)
  have hSub : graftKleinAtlasTile g b ⊆ S := by
    intro q hq
    have h := graftOriginAtlasPlane_supports_roof_all g hCover hOrder o q hq.1
    rw [graftOriginKleinRoof_eq_plane_all g hCover hOrder b q hq] at h
    exact h
  have hGlobal := (closure_minimal hSub hS) (graftKleinCorner_mem_closure_atlasTile g b i)
  have hC' : (QuotientGroup.mk (graftKleinChart g b) : PSL2) = QuotientGroup.mk B :=
    (graftKleinChart_mk g b).trans hB.symm
  have hRoot : (QuotientGroup.mk (graftKleinChart g o) : PSL2) = QuotientGroup.mk (1 : SL(2, ℝ)) := by
    rw [graftKleinChart_mk,QuotientGroup.mk_one]
    change (1 : PSL2) * (canonicalGraftAtlas g).chart (.inl g.mark.1) = _
    rw [one_mul,(canonicalGraftAtlas g).root_chart]
  change graftOriginKleinPlane g b.1 (graftKleinChart g b) (graftKleinCorner (graftKleinChart g b) i) ≤
    graftOriginKleinPlane g o.1 (graftKleinChart g o) (graftKleinCorner (graftKleinChart g b) i) at hGlobal
  rw [graftOriginKleinPlane_eval,graftOriginKleinWeight_eq_of_mk g hP hC b.1 _ B hC' i,
    graftOriginKleinPlane_eq_of_mk g hP hC o.1 _ 1 hRoot,graftKleinCorner_eq_of_mk _ B hC' i] at hGlobal
  exact hGlobal

end WP.V5.Brownian.BC.GraftDeterministic
