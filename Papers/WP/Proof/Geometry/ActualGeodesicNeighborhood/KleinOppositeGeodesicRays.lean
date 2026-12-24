import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinVertexStar

/-! The two outgoing rays of one original unit-speed geodesic are
literally opposite in the local affine Klein chart. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.HyperbolicGaussBonnet

/-- Two points on opposite sides of an original geodesic basepoint give
opposite Klein rays, with a strictly positive scalar accounting for their
possibly different physical distances. -/
theorem actual_klein_opposite_geodesic_rays
    (a : ℝ → ℍ) (ha : Isometry a) (s u t : ℝ) (hs : s < u) (ht : u < t) :
    ∃ l : ℝ, 0 < l ∧
      klein (a s) - klein (a u) = l • (-(klein (a t) - klein (a u))) := by
  let x := klein (a s)
  let p := klein (a u)
  let y := klein (a t)
  have hMem : p ∈ segment ℝ x y := by
    rw [← klein_image_isometric_interval a ha s t]
    exact mem_image_of_mem _ (mem_image_of_mem _ (Icc_subset_uIcc ⟨hs.le,ht.le⟩))
  obtain ⟨r,q,hr,hq,hSum,hEq⟩ := hMem
  have hx : x ≠ p := fun h => hs.ne (ha.injective (klein_injective h))
  have hy : y ≠ p := fun h => ht.ne' (ha.injective (klein_injective h))
  have hr' : 0 < r := by
    by_contra! he
    have hz := le_antisymm he hr
    have hOne : q = 1 := by linarith
    exact hy (by simpa only [hz,hOne,zero_smul,one_smul,zero_add] using hEq)
  have hq' : 0 < q := by
    by_contra! he
    have hz := le_antisymm he hq
    have hOne : r = 1 := by linarith
    exact hx (by simpa only [hz,hOne,zero_smul,one_smul,add_zero] using hEq)
  have hZero : r • (x - p) + q • (y - p) = 0 := by
    rw [smul_sub,smul_sub,show r • x - r • p + (q • y - q • p) =
      (r • x + q • y) - (r • p + q • p) by abel,hEq,← add_smul,hSum,one_smul,sub_self]
  refine ⟨q / r,div_pos hq' hr',?_⟩
  change x - p = (q / r) • (-(y - p))
  have hSolve : r • (x - p) = -(q • (y - p)) := eq_neg_of_add_eq_zero_left hZero
  have hScaled := congrArg (fun x : ℂ => r⁻¹ • x) hSolve
  rw [smul_smul,inv_mul_cancel₀ hr'.ne',one_smul,← smul_neg,smul_smul,
    show r⁻¹ * q = q / r by rw [div_eq_mul_inv,mul_comm]] at hScaled
  exact hScaled

end WP.V5.Stage1.GeodesicNeighborhood
