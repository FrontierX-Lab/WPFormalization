import Papers.WP.Proof.Geometry.ExtremeArgumentInjection

noncomputable section
open Set
open WP.Geometry.PlanarVertices

namespace WP.Geometry.CyclicBoundary

/-- A true extreme point cannot be a positive center-direction combination of two set
points with coefficient sum below one: it would lie strictly between the interior center
and a genuine convex combination of those set points. -/
theorem extreme_combo_sum_ge_one (S : Set ℂ) (hS : Convex ℝ S) (c : ℂ)
    (hc : c ∈ interior S) {x a b : ℂ} (hx : x ∈ S.extremePoints ℝ)
    (ha : a ∈ S) (hb : b ∈ S) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hrep : x - c = s • (a - c) + t • (b - c)) : 1 ≤ s + t := by
  let u := s + t
  have hu0 : 0 < u := by
    by_contra! hu
    have hs0 : s = 0 := by dsimp only [u] at hu; linarith
    have ht0 : t = 0 := by dsimp only [u] at hu; linarith
    rw [hs0, ht0, zero_smul, zero_smul, add_zero] at hrep
    exact extreme_ne_interior_center S c hc hx (sub_eq_zero.mp hrep)
  by_contra! hu1
  let y := (s / u) • a + (t / u) • b
  have hw : s / u + t / u = 1 := by rw [← add_div]; exact div_self hu0.ne'
  have hy : y ∈ S := hS ha hb (div_nonneg hs hu0.le) (div_nonneg ht hu0.le) hw
  have hre : (1 - u) • c + s • a + t • b = x := by
    calc
      _ = c + (s • (a - c) + t • (b - c)) := by
        dsimp only [u]
        rw [sub_smul, add_smul, one_smul, smul_sub, smul_sub]
        abel
      _ = c + (x - c) := by rw [← hrep]
      _ = x := by abel
  have hxline : AffineMap.lineMap c y u = x := by
    rw [AffineMap.lineMap_apply_module]
    dsimp only [y]
    have hus : u * (s / u) = s := by field_simp
    have hut : u * (t / u) = t := by field_simp
    rw [smul_add, smul_smul, smul_smul, hus, hut]
    simpa only [add_assoc] using hre
  have hopen : x ∈ openSegment ℝ c y := hxline ▸ lineMap_mem_openSegment ℝ c y ⟨hu0, hu1⟩
  exact extreme_ne_interior_center S c hc hx (hx.2 (interior_subset hc) hy hopen).symm

/-- If a point passes beyond the line joining two genuine extreme endpoints, then both
of its coefficients in their center-direction basis are positive.  A nonpositive coefficient
would express one extreme endpoint as a forbidden small positive combination. -/
theorem positive_coefficients_of_sum_gt_one (S : Set ℂ) (hS : Convex ℝ S) (c : ℂ)
    (hc : c ∈ interior S) {a b x : ℂ} (ha : a ∈ S.extremePoints ℝ)
    (hb : b ∈ S.extremePoints ℝ) (hx : x ∈ S) (s t : ℝ)
    (hrep : x - c = s • (a - c) + t • (b - c)) (hsum : 1 < s + t) :
    0 < s ∧ 0 < t := by
  have hspos : 0 < s := by
    by_contra! hs
    have htpos : 0 < t := by linarith
    have hbrep : b - c = (-s / t) • (a - c) + (1 / t) • (x - c) := by
      rw [hrep, smul_add, smul_smul, smul_smul]
      have hfirst : (-s / t) + (1 / t) * s = 0 := by ring
      have hsecond : (1 / t) * t = 1 := by field_simp
      rw [hsecond, ← add_assoc, ← add_smul, hfirst, zero_smul, one_smul, zero_add]
    have hge := extreme_combo_sum_ge_one S hS c hc hb ha.1 hx (-s / t) (1 / t)
      (div_nonneg (neg_nonneg.mpr hs) htpos.le) (by positivity) hbrep
    have hcoeff : (-s / t) + 1 / t < 1 := by
      rw [← add_div]
      apply (div_lt_one htpos).mpr
      linarith
    exact hcoeff.not_ge hge
  have htpos : 0 < t := by
    by_contra! ht
    have hrep' : x - c = t • (b - c) + s • (a - c) := by rw [hrep, add_comm]
    have harep : a - c = (-t / s) • (b - c) + (1 / s) • (x - c) := by
      rw [hrep', smul_add, smul_smul, smul_smul]
      have hfirst : (-t / s) + (1 / s) * t = 0 := by ring
      have hsecond : (1 / s) * s = 1 := by field_simp
      rw [hsecond, ← add_assoc, ← add_smul, hfirst, zero_smul, one_smul, zero_add]
    have hge := extreme_combo_sum_ge_one S hS c hc ha hb.1 hx (-t / s) (1 / s)
      (div_nonneg (neg_nonneg.mpr ht) hspos.le) (by positivity) harep
    have hcoeff : (-t / s) + 1 / s < 1 := by
      rw [← add_div]
      apply (div_lt_one hspos).mpr
      linarith
    exact hcoeff.not_ge hge
  exact ⟨hspos, htpos⟩

end WP.Geometry.CyclicBoundary
