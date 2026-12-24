import Papers.WP.Proof.Local.CoreCover.KleinSupportingChord
import Papers.WP.Proof.Geometry.FiniteHullHalfplanes
import Mathlib.Analysis.LocallyConvex.Separation

/-! Exterior points of a full-dimensional hull of complete hyperbolic
lines lie in a physical open halfplane bounded by a line in the hull. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CoreCover

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.ClusterHulls WP.External.ShortSupportingPieceGeometry
open WP.Geometry.CircularSectors WP.Geometry.FiniteHalfspaces

private theorem strict_affine_at_interior {K : Set ℂ} {f : ℂ →ᴬ[ℝ] ℝ}
    (hf : f.contLinear ≠ 0) (hF : ∀ x ∈ K, f x ≤ 0)
    {c : ℂ} (hc : c ∈ interior K) : f c < 0 := by
  let F : Fin 1 → ℂ →ᴬ[ℝ] ℝ := fun _ => f
  have hsub : K ⊆ affineRegion F := fun x hx _ => hF x hx
  exact supporting_value_at_center_neg F 0 hf c (interior_mono hsub hc)

private theorem supporting_from_inner_disk {K : Set ℂ} (hC : Convex ℝ K) (hK : IsClosed K)
    {c x : ℂ} (hc : c ∈ interior K) (hx : x ∉ K) (hcN : ‖c‖ < 1) (hxN : ‖x‖ ≤ 1) :
    ∃ q : ℂ, ∃ f : ℂ →ᴬ[ℝ] ℝ, q ∈ K ∧ ‖q‖ < 1 ∧ f.contLinear ≠ 0 ∧
      (∀ z ∈ K, f z ≤ 0) ∧ f q = 0 ∧ 0 < f x := by
  let p : ℝ → ℂ := AffineMap.lineMap c x
  let S := Icc (0 : ℝ) 1 ∩ p ⁻¹' K
  have hP : Continuous p := by dsimp [p]; fun_prop
  have hS : IsCompact S := isCompact_Icc.inter_right (hK.preimage hP)
  obtain ⟨t,ht,hMax⟩ := hS.exists_isMaxOn (show S.Nonempty from
    ⟨0,⟨left_mem_Icc.mpr zero_le_one,by simpa [p] using interior_subset hc⟩⟩)
    continuous_id.continuousOn
  have ht1 : t < 1 := by
    refine lt_of_le_of_ne ht.1.2 ?_
    intro he
    exact hx (by simpa [p,he] using ht.2)
  let q := p t
  have hq : q ∈ K := ht.2
  have hqN : ‖q‖ < 1 := by
    have h0 : 0 ≤ t := ht.1.1
    have h1 : 0 < 1 - t := sub_pos.mpr ht1
    change ‖AffineMap.lineMap c x t‖ < 1
    rw [AffineMap.lineMap_apply_module]
    calc
      ‖(1 - t) • c + t • x‖ ≤ ‖(1 - t) • c‖ + ‖t • x‖ := norm_add_le _ _
      _ = (1 - t) * ‖c‖ + t * ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1.le, Real.norm_of_nonneg h0]
      _ < (1 - t) * 1 + t * 1 := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left hcN h1) (mul_le_mul_of_nonneg_left hxN h0)
      _ = 1 := by ring
  have hqInt : q ∉ interior K := by
    intro h
    obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hP) t h
    let e := min (ε/2) ((1-t)/2)
    have he : 0 < e := lt_min (half_pos hε) (half_pos (sub_pos.mpr ht1))
    have hte : t+e ∈ ball t ε := by
      have hl : e ≤ ε/2 := min_le_left _ _
      rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos he]
      linarith only [hl,hε]
    have hte1 : t+e ≤ 1 := by
      have hl : e ≤ (1-t)/2 := min_le_right _ _
      linarith only [ht1,hl]
    have hv : p (t+e) ∈ interior K := hBall hte
    have hvK : p (t+e) ∈ K := interior_subset hv
    have heK : t+e ∈ S :=
      ⟨⟨by linarith only [ht.1.1,he], hte1⟩,hvK⟩
    have hle : t+e ≤ t := hMax heK
    linarith only [he,hle]
  obtain ⟨L,hL,hSupport⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hC hqInt ⟨c,hc⟩
  let f := L.toContinuousAffineMap - ContinuousAffineMap.const ℝ ℂ (L q)
  have hF (z : ℂ) : f z = L z - L q := rfl
  have hf : f.contLinear ≠ 0 := by simpa [f] using hL
  have hNonpos (z : ℂ) (hz : z ∈ K) : f z ≤ 0 := by
    rw [hF,sub_nonpos]
    exact hSupport z hz
  have hqF : f q = 0 := by rw [hF,sub_self]
  have hcF := strict_affine_at_interior hf hNonpos hc
  have hqLin : f q = (1-t)*f c + t*f x := by
    change f (AffineMap.lineMap c x t) = _
    rw [ContinuousAffineMap.apply_lineMap,AffineMap.lineMap_apply_ring]
  refine ⟨q,f,hq,hqN,hf,hNonpos,hqF,?_⟩
  by_contra! hNot
  have hh := mul_nonpos_of_nonneg_of_nonpos ht.1.1 hNot
  have hh' := mul_neg_of_pos_of_neg (sub_pos.mpr ht1) hcF
  linarith only [hqF,hqLin,hh,hh']

/-- A separating affine line is exact in the physical chart; its entire
finite hyperbolic zero locus lies in the genuine closed geodesic hull. -/
theorem outside_ideal_hull_supporting_affine (W : Set ℍ)
    (hW : ∀ z ∈ W, ∃ L : Set ℍ, IsLine L ∧ z ∈ L ∧ L ⊆ W)
    {c x : ℍ} (hc : klein c ∈ interior (closedIdealHull W))
    (hx : x ∉ closedGeodesicHull W) :
    ∃ (f : ℂ →ᴬ[ℝ] ℝ) (P : SL(2,ℝ)), f.contLinear ≠ 0 ∧ 0 < f (klein x) ∧
      (∀ y ∈ closedGeodesicHull W, f (klein y) ≤ 0) ∧
      {y : ℍ | f (klein y) = 0} = range (conjugateAxis P) ∧
      range (conjugateAxis P) ⊆ closedGeodesicHull W := by
  have hEq := klein_closedGeodesicHull_eq_ideal W hW
  have hX : klein x ∉ closedIdealHull W := by
    intro hxK
    have hBall : klein x ∈ ball (0 : ℂ) 1 := by simpa using klein_norm_lt_one x
    have hMem := hEq.symm ▸ (show klein x ∈ closedIdealHull W ∩ ball (0 : ℂ) 1 from
      ⟨hxK,hBall⟩)
    obtain ⟨y,hy,he⟩ := hMem
    exact hx (klein_injective he ▸ hy)
  obtain ⟨q,f,hq,hqN,hf,hSign,hqF,hPos⟩ := supporting_from_inner_disk
    (convex_convexHull ℝ (kleinIdealEndpoints W)).closure (closedIdealHull_isCompact W).isClosed
    hc hX (klein_norm_lt_one c) (klein_norm_lt_one x).le
  obtain ⟨a,b,ha,hb,haF,hbF,hab⟩ := support_has_two_ideal_ends W f hSign hq hqF hqN
  have hInc : kleinIdealEndpoints W ⊆ closedIdealHull W :=
    fun _ h => subset_closure (subset_convexHull ℝ _ h)
  have hNorm (v : ℂ) (hv : v ∈ kleinIdealEndpoints W) : ‖v‖ = 1 :=
    by simpa only [mem_sphere,dist_zero_right] using hv.2
  obtain ⟨P,hP⟩ := ideal_chord_zero_eq_conjugate_axis hf hab haF hbF (hNorm a ha) (hNorm b hb)
  refine ⟨f,P,hf,hPos,fun y hy => hSign _ (show klein y ∈ closedIdealHull W from
    (show klein y ∈ closedIdealHull W ∩ ball (0 : ℂ) 1 from hEq ▸ ⟨y,hy,rfl⟩).1),hP,?_⟩
  rw [←hP]
  intro y hy
  have hSeg := affine_zero_mem_ideal_segment hf hab haF hbF (hNorm a ha) (hNorm b hb)
    hy (klein_norm_lt_one y)
  have hH : klein y ∈ closedIdealHull W :=
    (convex_convexHull ℝ (kleinIdealEndpoints W)).closure.segment_subset (hInc ha) (hInc hb)
      (openSegment_subset_segment ℝ a b hSeg)
  have hBall : klein y ∈ ball (0 : ℂ) 1 := by simpa using klein_norm_lt_one y
  have hMem := hEq.symm ▸ (show klein y ∈ closedIdealHull W ∩ ball (0 : ℂ) 1 from ⟨hH,hBall⟩)
  obtain ⟨z,hz,he⟩ := hMem
  exact klein_injective he ▸ hz

/-- A point on the ideal circle outside a full-dimensional ideal hull
lies beyond a supporting chord with both endpoints in that same ideal hull. -/
theorem ideal_point_outside_hull_has_supporting_chord (W : Set ℍ)
    {c x : ℂ} (hc : c ∈ interior (closedIdealHull W))
    (hcN : ‖c‖ < 1) (hx : x ∉ closedIdealHull W) (hxN : ‖x‖ = 1) :
    ∃ (f : ℂ →ᴬ[ℝ] ℝ) (a b : ℂ), a ∈ kleinIdealEndpoints W ∧ b ∈ kleinIdealEndpoints W ∧
      a ≠ b ∧ f.contLinear ≠ 0 ∧ f a = 0 ∧ f b = 0 ∧ f c < 0 ∧ 0 < f x ∧
      ∀ y ∈ closedIdealHull W, f y ≤ 0 := by
  obtain ⟨q, f, hq, hqN, hf, hSupport, hqF, hPos⟩ := supporting_from_inner_disk
    (convex_convexHull ℝ (kleinIdealEndpoints W)).closure (closedIdealHull_isCompact W).isClosed
    hc hx hcN hxN.le
  obtain ⟨a, b, ha, hb, haF, hbF, hab⟩ := support_has_two_ideal_ends W f hSupport hq hqF hqN
  exact ⟨f, a, b, ha, hb, hab, hf, haF, hbF, strict_affine_at_interior hf hSupport hc, hPos, hSupport⟩

end WP.V5.Local.CoreCover
