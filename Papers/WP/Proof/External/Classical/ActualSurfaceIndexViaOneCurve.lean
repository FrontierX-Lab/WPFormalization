import Papers.WP.Proof.External.Classical.ActualOneCurveCohomologyBounds

/-!
# Surface index without high-twist vanishing

The restriction of -(bm+1)X + amY to X has fixed degree -a. Thus it
has no sections for a>0 and its first cohomology has constant rank.
The second cohomology upstairs has at most linear growth by exactness.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.NefFoundations

variable {K : Type} [Field K] {T : Scheme.{0}} {p : T ⟶ Spec (CommRingCat.of K)}

namespace OneCurveTwists

variable {X Y Z : SurfacePointCut p} (E : OneCurveTwists X Y Z)

/-- The shifted ray has constant degree on the first curve. -/
theorem ray_euler (m : ℕ) :
    (E.A (Y.rank * m + 1) (X.rank * m)).euler = (E.A 0 0).euler - X.rank := by
  obtain ⟨u, _, hX, _⟩ := E.point_differences.first_differences
  have hz := hX 0 0
  have he := hX (Y.rank * m + 1) (X.rank * m)
  simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero] at hz
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul] at he
  linarith only [hz, he, (E.restrictX 0 0).euler,
    (E.restrictX (Y.rank * m + 1) (X.rank * m)).euler]

theorem ray_curve_zero (ha : 0 < X.rank) (m : ℕ) :
    Subsingleton (E.A (Y.rank * m + 1) (X.rank * m)).H₀ := by
  by_contra! hn
  obtain ⟨C, h⟩ := E.effective m hn
  linarith only [E.ray_euler m, h.euler, Nat.cast_nonneg (α := ℝ) C.rank,
    (Nat.cast_pos.mpr ha : (0 : ℝ) < X.rank)]

/-- The first cohomology on the curve along this ray never changes rank. -/
theorem ray_first (ha : 0 < X.rank) (m : ℕ) :
    Module.finrank K (E.A (Y.rank * m + 1) (X.rank * m)).H₁ =
      Module.finrank K (E.A 1 0).H₁ := by
  have hz := E.ray_curve_zero ha m
  have hx := E.ray_curve_zero ha 0
  have h := (E.ray_euler m).trans (E.ray_euler 0).symm
  unfold CurveTerms.euler at h
  rw [Module.finrank_zero_of_subsingleton (M := (E.A (Y.rank * m + 1) (X.rank * m)).H₀),
    Module.finrank_zero_of_subsingleton (M := (E.A (Y.rank * 0 + 1) (X.rank * 0)).H₀)] at h
  simpa using h

/-- Only one effectiveness test on each ray point is used. -/
theorem ray_surface_zero (ha : 0 < X.rank) (m : ℕ) :
    Subsingleton (E.S (Y.rank * m + 1) (X.rank * m)).H₀ := by
  let n := Y.rank * m + 1
  let j := X.rank * m
  have h (i : ℕ) (hi : n ≤ i) : Subsingleton (E.A i j).H₀ := by
    induction i, hi using Nat.le_induction with
    | base => exact E.ray_curve_zero ha m
    | succ i _ ih => exact (E.cutXX i j).zero_left ih
  obtain ⟨k, hk, hk'⟩ := E.vanish m
  exact Nat.decreasingInduction
    (motive := fun i _ => n ≤ i → Subsingleton (E.S i j).H₀)
    (fun i _ ih hi => (E.restrictX i j).low (h i hi) (ih (Nat.le_succ_of_le hi)))
    (fun _ => hk') hk le_rfl

/-- The uniform linear bound requires no H² vanishing, even at a single twist. -/
theorem ray_bound (ha : 0 < X.rank) (m : ℕ) :
    (E.S (Y.rank * m + 1) (X.rank * m)).euler ≤
      ((Module.finrank K (E.S 0 0).H₂ : ℝ) +
        (Y.rank + 1 : ℝ) * Module.finrank K (E.A 1 0).H₁) * (m + 1 : ℝ) := by
  have hz := E.ray_surface_zero ha m
  have h := E.second_grid (Y.rank * m + 1) (X.rank * m)
  rw [E.ray_first ha m] at h
  let r := Module.finrank K (E.S 0 0).H₂
  let s := Module.finrank K (E.A 1 0).H₁
  have hb : Module.finrank K (E.S (Y.rank * m + 1) (X.rank * m)).H₂ ≤
      (r + (Y.rank + 1) * s) * (m + 1) := by
    refine h.trans ?_
    rw [Nat.add_mul r, Nat.mul_right_comm (Y.rank + 1)]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      (Nat.mul_le_mul_right _ (by nlinarith : Y.rank * m + 1 ≤ (Y.rank + 1) * (m + 1)))
  unfold SurfaceTerms.euler
  rw [Module.finrank_zero_of_subsingleton (M := (E.S _ _).H₀)]
  apply le_trans (add_le_of_nonpos_left (by simp))
  exact_mod_cast hb

include E in
/-- The zero self-intersection case is immediate. For positive rank,
translate one step in the negative direction and use the linear bound. -/
theorem index : (X.rank : ℝ) * Z.rank ≤ (Y.rank : ℝ) ^ 2 := by
  by_cases h : X.rank = 0
  · simpa only [h, Nat.cast_zero, zero_mul] using sq_nonneg (Y.rank : ℝ)
  have ha := Nat.pos_of_ne_zero h
  obtain ⟨u, v, hX, hY⟩ := E.point_differences.first_differences
  let χ := fun i j : ℕ => (E.S (i + 1) j).euler
  let C := (Module.finrank K (E.S 0 0).H₂ : ℝ) +
    (Y.rank + 1 : ℝ) * Module.finrank K (E.A 1 0).H₁
  apply actualSurfaceMixedDegree_from_restrictions χ (u + X.rank) (v - Y.rank) C
    X.rank Y.rank Z.rank ha
  · unfold C
    positivity
  · intro i j
    dsimp only [χ]
    rw [hX, Nat.cast_add, Nat.cast_one]
    ring
  · intro i j
    dsimp only [χ]
    rw [hY, Nat.cast_add, Nat.cast_one]
    ring
  · exact E.ray_bound ha

end OneCurveTwists

end WP.NefFoundations
