import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.Strict.Extreme

noncomputable section
open Set

namespace WP.Geometry.PlanarVertices

/-- The interior center is never itself an extreme vertex. -/
theorem extreme_ne_interior_center (S : Set ℂ) (c : ℂ) (hc : c ∈ interior S)
    {x : ℂ} (hx : x ∈ S.extremePoints ℝ) : x ≠ c := by
  rintro rfl
  exact Set.disjoint_left.mp (disjoint_interior_extremePoints S) hc hx

/-- Distinct extreme vertices cannot share a ray from a genuine interior center.
The proof includes vertices on a surrounding ideal circle without removing them. -/
theorem extreme_eq_of_same_ray (S : Set ℂ) (c : ℂ) (hc : c ∈ interior S)
    {x y : ℂ} (hx : x ∈ S.extremePoints ℝ) (hy : y ∈ S.extremePoints ℝ)
    (hray : SameRay ℝ (x - c) (y - c)) : x = y := by
  have hxc := extreme_ne_interior_center S c hc hx
  have hyc := extreme_ne_interior_center S c hc hy
  obtain ⟨r, hr, hxy⟩ := hray.exists_pos_right (sub_ne_zero.mpr hxc) (sub_ne_zero.mpr hyc)
  rcases lt_trichotomy r 1 with hlt | heq | hgt
  · have hxline : AffineMap.lineMap c y r = x := by
      rw [AffineMap.lineMap_apply_module', ← hxy]
      abel
    have hseg : x ∈ openSegment ℝ c y := hxline ▸ lineMap_mem_openSegment ℝ c y ⟨hr, hlt⟩
    exact (hxc (hx.2 (interior_subset hc) hy.1 hseg).symm).elim
  · rw [heq, one_smul] at hxy
    simpa using congrArg (fun z : ℂ => z + c) hxy
  · have hyr : r⁻¹ • (x - c) = y - c := by rw [hxy, inv_smul_smul₀ hr.ne']
    have hyline : AffineMap.lineMap c x r⁻¹ = y := by
      rw [AffineMap.lineMap_apply_module', hyr]
      abel
    have hseg : y ∈ openSegment ℝ c x := hyline ▸
      lineMap_mem_openSegment ℝ c x ⟨inv_pos.mpr hr, inv_lt_one_of_one_lt₀ hgt⟩
    exact (hyc (hy.2 (interior_subset hc) hx.1 hseg).symm).elim

theorem arg_injOn_extremePoints (S : Set ℂ) (c : ℂ) (hc : c ∈ interior S) :
    Set.InjOn (fun x : ℂ => (x - c).arg) (S.extremePoints ℝ) := by
  intro x hx y hy harg
  exact extreme_eq_of_same_ray S c hc hx hy (Complex.sameRay_of_arg_eq harg)

end WP.Geometry.PlanarVertices
