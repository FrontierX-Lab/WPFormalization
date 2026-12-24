import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinAtlasLocal

/-! Agreement of the actual tile planes on every finite overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Metric Filter
open scoped Topology
open WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry

private theorem orient_continuous (a b : ℂ) : Continuous (orient a b) := by
  unfold orient cross
  fun_prop

/-- A true tile's interior excludes every other original atlas tile. -/
theorem finiteOriginKleinAtlasTile_eq_of_interior (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val)
    (a b : Vertex (.inl t.val) × R.cusps.lift.group) (q : ℂ)
    (ha : q ∈ interior (finiteOriginKleinAtlasTile t R a))
    (hb : q ∈ finiteOriginKleinAtlasTile t R b) : a = b := by
  by_contra hne
  have hCl := subset_closure_finiteOriginKleinAtlasTile_interior t R b hb
  obtain ⟨p,hA,hB⟩ := mem_closure_iff_nhds.mp hCl _
    (isOpen_interior.mem_nhds ha)
  exact Set.disjoint_left.mp (finiteOriginKleinAtlasTiles_interiors_disjoint t R hne) hA hB

private theorem exists_off_seam_in_open {U : Set ℂ} (hU : IsOpen U) {p : ℂ} (hp : p ∈ U)
    (u v w : ℂ) (hW : orient u v w ≠ 0) : ∃ y ∈ U, orient u v y ≠ 0 := by
  by_cases h : orient u v p = 0
  · let path (s : ℝ) := (1-s) • p+s • w
    have hPath : Continuous path := by dsimp only [path]; fun_prop
    have hZero : path 0 = p := by simp [path]
    have hNear : path ⁻¹' U ∈ 𝓝 (0:ℝ) :=
      hPath.continuousAt (by simpa only [hZero] using hU.mem_nhds hp)
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hNear
    have hs : ε/2 ∈ ball (0:ℝ) ε := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
      linarith only [hε]
    refine ⟨path (ε/2),hBall hs,?_⟩
    rw [show path (ε/2) = (1-ε/2) • p+(ε/2) • w from rfl,
      orient_combo _ _ _ _ _ _ (by ring),h,mul_zero,zero_add]
    exact mul_ne_zero (half_pos hε).ne' hW
  · exact ⟨p,hp,h⟩

/-- A side point belongs only to the original two attached tiles.
The interior-disjointness is applied off the seam in a genuine open set. -/
theorem finiteOriginKleinAtlasTiles_only_side_pair (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val)
    (a b c : Vertex (.inl t.val) × R.cusps.lift.group) (j k : Fin 3)
    (h₀ : finiteOriginKleinTileCorner t R a j = finiteOriginKleinTileCorner t R b (k+1))
    (h₁ : finiteOriginKleinTileCorner t R a (j+1) = finiteOriginKleinTileCorner t R b k)
    (q : ℂ) (hq : q ∈ finiteOriginKleinAtlasTile t R a)
    (hSide : orient (finiteOriginKleinTileCorner t R a j)
      (finiteOriginKleinTileCorner t R a (j+1)) q = 0)
    (hc : q ∈ finiteOriginKleinAtlasTile t R c) : c = a ∨ c = b := by
  let G := finiteOriginKleinTileCorner t R a
  let s := orient (G j) (G (j+1))
  obtain ⟨ε,hε,hLocal⟩ := finiteOriginKleinAtlasTile_side_neighborhood t R a b j k h₀ h₁ hq hSide
  let U := ball q ε ∩ interior (finiteOriginKleinAtlasTile t R c)
  have hU : IsOpen U := isOpen_ball.inter isOpen_interior
  have hCl := subset_closure_finiteOriginKleinAtlasTile_interior t R c hc
  obtain ⟨p,hpQ,hpC⟩ := mem_closure_iff_nhds.mp hCl (ball q ε) (ball_mem_nhds q hε)
  obtain ⟨y,hy,hyS⟩ := exists_off_seam_in_open hU (show p ∈ U from ⟨hpQ,hpC⟩)
    (G j) (G (j+1)) (G (j+2)) (finiteOriginKleinTileCorner_orient_pos t R a j).ne'
  have hyQ : y ∈ ball q ε := hy.1
  have hyC : y ∈ interior (finiteOriginKleinAtlasTile t R c) := hy.2
  have hyD : y ∈ ball (0:ℂ) 1 := (interior_subset hyC).1
  have hCont : Continuous s := orient_continuous _ _
  have hbN : ball q ε ∩ ball (0:ℂ) 1 ∈ 𝓝 y :=
    (isOpen_ball.inter isOpen_ball).mem_nhds ⟨hyQ,hyD⟩
  rcases lt_or_gt_of_ne hyS with hNeg | hPos
  · apply Or.inr
    have hn : {z | s z < 0} ∈ 𝓝 y := (isOpen_lt hCont continuous_const).mem_nhds hNeg
    have hyB : y ∈ interior (finiteOriginKleinAtlasTile t R b) := by
      apply mem_interior_iff_mem_nhds.mpr
      apply Filter.mem_of_superset (inter_mem hbN hn)
      intro z hz
      have hs : s z < 0 := hz.2
      exact (hLocal z hz.1.1 hz.1.2).2.mpr hs.le
    exact (finiteOriginKleinAtlasTile_eq_of_interior t R b c y hyB (interior_subset hyC)).symm
  · apply Or.inl
    have hn : {z | 0 < s z} ∈ 𝓝 y := (isOpen_lt continuous_const hCont).mem_nhds hPos
    have hyA : y ∈ interior (finiteOriginKleinAtlasTile t R a) := by
      apply mem_interior_iff_mem_nhds.mpr
      apply Filter.mem_of_superset (inter_mem hbN hn)
      intro z hz
      have hs : 0 < s z := hz.2
      exact (hLocal z hz.1.1 hz.1.2).1.mpr hs.le
    exact (finiteOriginKleinAtlasTile_eq_of_interior t R a c y hyA (interior_subset hyC)).symm

/-- The affine pieces associated to all original atlas lifts agree whenever
their finite cells meet at a point. -/
theorem finiteOriginKleinAtlasPlanes_agree_all (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (a c : Vertex (.inl t.val) × R.cusps.lift.group) (q : ℂ)
    (ha : q ∈ finiteOriginKleinAtlasTile t R a) (hc : q ∈ finiteOriginKleinAtlasTile t R c) :
    finiteOriginKleinAtlasPlane t R a q = finiteOriginKleinAtlasPlane t R c q := by
  rcases finiteOriginKleinAtlasTile_interior_or_side t R a ha with hInt | ⟨j,hSide⟩
  · rw [finiteOriginKleinAtlasTile_eq_of_interior t R a c q hInt hc]
  · obtain ⟨b,k,h₀,h₁,hOrder⟩ := actual_finiteAtlas_klein_side_partner_all t R a j
    rcases finiteOriginKleinAtlasTiles_only_side_pair t R a b c j k h₀ h₁ q ha hSide hc with
      rfl | rfl
    · rfl
    · have he := hOrder q ha.1
      exact le_antisymm (he.1 hSide.ge) (he.2 hSide.le)

theorem finiteOriginKleinAtlasPlanes_agree (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (hN : 2 ≤ t.val.1.numLeaves)
    (a c : Vertex (.inl t.val) × R.cusps.lift.group) (q : ℂ)
    (ha : q ∈ finiteOriginKleinAtlasTile t R a) (hc : q ∈ finiteOriginKleinAtlasTile t R c) :
    finiteOriginKleinAtlasPlane t R a q = finiteOriginKleinAtlasPlane t R c q :=
  finiteOriginKleinAtlasPlanes_agree_all t R a c q ha hc

end WP.V5.Brownian.BC
