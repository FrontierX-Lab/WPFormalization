import Papers.WP.Proof.Spectral.Funnel.SchulzeReflection.Distances

/-! Both zero source lengths are distances of genuine fixed mirrors. The
statements quantify every positive epsilon and use explicit actual points. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SchulzeReflection
open Set
open scoped MatrixGroups UpperHalfPlane

private theorem horizontal_distance_bound (a b y : ℝ) (hy : 0 < y) :
    dist (⟨⟨a, y⟩, hy⟩ : ℍ) (⟨⟨b, y⟩, hy⟩ : ℍ) ≤ |a - b| / y := by
  have hd := UpperHalfPlane.dist_le_dist_coe_div_sqrt
    (⟨⟨a, y⟩, hy⟩ : ℍ) (⟨⟨b, y⟩, hy⟩ : ℍ)
  change dist (⟨⟨a, y⟩, hy⟩ : ℍ) (⟨⟨b, y⟩, hy⟩ : ℍ) ≤
    dist (⟨a, y⟩ : ℂ) ⟨b, y⟩ / Real.sqrt (y * y) at hd
  have he : (⟨a, y⟩ : ℂ) - ⟨b, y⟩ = ((a - b : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  simpa only [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs,
    Real.sqrt_mul_self hy.le] using hd

theorem vertical_mirrors_zero_distance (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ u v : ℍ, mirror3 • u = u ∧ mirror2 • v = v ∧ dist u v < epsilon := by
  let y := 2 / epsilon
  have hy : 0 < y := div_pos (by norm_num) hepsilon
  refine ⟨⟨⟨0, y⟩, hy⟩, ⟨⟨1, y⟩, hy⟩, (mirror3_fixed _).2 rfl,
    (mirror2_fixed _).2 rfl, ?_⟩
  have hd := horizontal_distance_bound 0 1 y hy
  norm_num at hd
  apply lt_of_le_of_lt hd
  change (2 / epsilon)⁻¹ < epsilon
  field_simp
  linarith

theorem circle_vertical_zero_distance (s epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ u v : ℍ, mirror1 s • u = u ∧ mirror3 • v = v ∧ dist u v < epsilon := by
  let q := radius s
  let t := epsilon / 2
  have hq : 0 < q := radius_pos s
  have ht : 0 < t := div_pos hepsilon (by norm_num)
  have hd : 0 < 1 + t ^ 2 := by positivity
  let x := 2 * q * t ^ 2 / (1 + t ^ 2)
  let y := 2 * q * t / (1 + t ^ 2)
  have hy : 0 < y := div_pos (mul_pos (mul_pos (by norm_num) hq) ht) hd
  let u : ℍ := ⟨⟨x, y⟩, hy⟩
  let v : ℍ := ⟨⟨0, y⟩, hy⟩
  refine ⟨u, v, ?_, (mirror3_fixed _).2 rfl, ?_⟩
  · rw [mirror1_fixed_circle]
    change (2 * q * t ^ 2 / (1 + t ^ 2) - q) ^ 2 +
      (2 * q * t / (1 + t ^ 2)) ^ 2 = q ^ 2
    field_simp
    ring
  · have hb := horizontal_distance_bound x 0 y hy
    have hx : 0 ≤ x := by dsimp [x]; positivity
    rw [sub_zero, abs_of_nonneg hx] at hb
    have he : x / y = t := by
      dsimp [x, y]
      field_simp
    rw [he] at hb
    exact lt_of_le_of_lt hb (by dsimp [t]; linarith)

theorem endpoint_circle_right_zero_distance (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ u v : ℍ, mirror1 0 • u = u ∧ mirror2 • v = v ∧ dist u v < epsilon := by
  let t := epsilon / 2
  have ht : 0 < t := div_pos hepsilon (by norm_num)
  have hd : 0 < 1 + t ^ 2 := by positivity
  let x := 1 / (1 + t ^ 2)
  let y := t / (1 + t ^ 2)
  have hy : 0 < y := div_pos ht hd
  let u : ℍ := ⟨⟨x, y⟩, hy⟩
  let v : ℍ := ⟨⟨1, y⟩, hy⟩
  refine ⟨u, v, ?_, (mirror2_fixed _).2 rfl, ?_⟩
  · rw [mirror1_fixed_circle, radius_zero]
    change (1 / (1 + t ^ 2) - 1 / 2) ^ 2 + (t / (1 + t ^ 2)) ^ 2 = (1 / 2 : ℝ) ^ 2
    field_simp
    ring
  · have hb := horizontal_distance_bound x 1 y hy
    have hx : x ≤ 1 := by
      dsimp [x]
      apply (div_le_iff₀ hd).2
      nlinarith [sq_nonneg t]
    rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hb
    have he : -(x - 1) / y = t := by
      dsimp [x, y]
      field_simp
      ring
    rw [he] at hb
    exact lt_of_le_of_lt hb (by dsimp [t]; linarith)

theorem mirrors_pairwise_disjoint (s : ℝ) (hs : 0 < s) :
    Disjoint {z : ℍ | mirror1 s • z = z} {z | mirror2 • z = z} ∧
      Disjoint {z : ℍ | mirror1 s • z = z} {z | mirror3 • z = z} ∧
      Disjoint {z : ℍ | mirror2 • z = z} {z | mirror3 • z = z} := by
  refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · intro z h1 h2
    have hc := circle_strictly_left s hs z h1
    have hv := (mirror2_fixed z).mp h2
    linarith
  · intro z h1 h3
    have hc := circle_strictly_left s hs z h1
    have hv := (mirror3_fixed z).mp h3
    linarith
  · intro z h2 h3
    have hv := (mirror2_fixed z).mp h2
    have hw := (mirror3_fixed z).mp h3
    linarith

end WP.V5.Spectral.SchulzeReflection
