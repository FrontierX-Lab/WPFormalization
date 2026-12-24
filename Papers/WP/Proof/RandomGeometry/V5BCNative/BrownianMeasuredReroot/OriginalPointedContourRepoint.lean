import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourFaceOrbits

/-! Distance labels at a new point of the successor graph keep its
bipartition and select two descending darts in every original face. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)

local notation "G" => c.contour.successorGraph
local notation "L" => c.contour.pointedLabel

private theorem successorGraph_connected : (G).Connected := by
  have hReach (x : Option V) : (G).Reachable x none := by
    cases x with
    | none => exact SimpleGraph.Reachable.refl _
    | some v =>
      apply SimpleGraph.Reachable.of_dist_ne_zero
      intro h
      have he := c.contour.successorGraph_dist_point v
      have hlo := c.contour.minimum_le v
      rw [h,Nat.cast_zero] at he
      omega
  exact ⟨fun x y => (hReach x).trans (hReach y).symm⟩

private theorem walk_parity {x y : Option V} (w : (G).Walk x y) :
    ((w.length : ℤ) - (L x - L y)) % 2 = 0 := by
  induction w with
  | nil => simp
  | @cons a b d h p ih =>
    rw [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    have hDown : c.contour.Down a b ∨ c.contour.Down b a := h
    rcases hDown with h' | h' <;> have he := c.contour.down_pointedLabel h' <;> omega

/-- The old labels determine the parity of distances to any vertex. -/
theorem repointed_distance_parity (x r : Option V) :
    (((G).dist x r : ℤ) - (L x - L r)) % 2 = 0 := by
  obtain ⟨p,hp⟩ := (successorGraph_connected c).exists_walk_length_eq_dist x r
  simpa only [hp] using walk_parity c p

/-- Every original successor edge links consecutive distance levels to
an arbitrary newly distinguished vertex. -/
theorem repointed_distance_step (r x y : Option V) (h : (G).Adj x y) :
    (G).dist y r + 1 = (G).dist x r ∨ (G).dist x r + 1 = (G).dist y r := by
  have hconn := successorGraph_connected c
  have hxy : (G).dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
  have hyx : (G).dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
  have h₁ : (G).dist x r ≤ 1 + (G).dist y r := by
    simpa only [hxy] using hconn.dist_triangle (u := x) (v := y) (w := r)
  have h₂ : (G).dist y r ≤ 1 + (G).dist x r := by
    simpa only [hyx] using hconn.dist_triangle (u := y) (v := x) (w := r)
  have hx := repointed_distance_parity c x r
  have hy := repointed_distance_parity c y r
  change c.contour.Down x y ∨ c.contour.Down y x at h
  rcases h with h | h <;> have he := c.contour.down_pointedLabel h <;> omega

/-- A dart decreases the distance to the new point along its edge. -/
def repointedDescends (r : Option V) (d : Dart n) : Prop :=
  (G).dist (c.dartVertex (dartFlip d)) r + 1 = (G).dist (c.dartVertex d) r

private theorem double_descent_indicator (a b : ℕ) (h : b + 1 = a ∨ a + 1 = b) :
    2 * (if b + 1 = a then (1 : ℤ) else 0) = 1 + (a : ℤ) - b := by
  split <;> omega

/-- Precisely two boundary darts descend in the actual four-dart face
at every choice of new distinguished vertex. -/
theorem repointed_face_descent_count (p : c.OppositeCornerPairing) (r : Option V) (d : Dart n) : by
    classical
    let f : Dart n → Dart n := c.facePermutation p
    let down := c.repointedDescends r
    exact (if down d then (1 : ℤ) else 0) + (if down (f d) then 1 else 0) +
      (if down (f (f d)) then 1 else 0) + (if down (f (f (f d))) then 1 else 0) = 2 := by
  classical
  let f : Dart n → Dart n := c.facePermutation p
  let a (k : Dart n) := (G).dist (c.dartVertex k) r
  have hNext (u : Dart n) : c.dartVertex (f u) = c.dartVertex (dartFlip u) :=
    c.facePermutation_moves_to_endpoint p u
  have hAdj (u : Dart n) : (G).Adj (c.dartVertex u) (c.dartVertex (f u)) :=
    (c.adjacent_iff_exists_dart _ _).mpr ⟨u,rfl,(hNext u).symm⟩
  have hDown (u : Dart n) : c.repointedDescends r u ↔ a (f u) + 1 = a u := by
    unfold repointedDescends
    dsimp only [a]
    rw [hNext]
  have hCount (u : Dart n) :
      2 * (if c.repointedDescends r u then (1 : ℤ) else 0) =
        1 + (a u : ℤ) - a (f u) := by
    simp only [hDown]
    exact double_descent_indicator (a u) (a (f u)) (c.repointed_distance_step r _ _ (hAdj u))
  have hCycle : f (f (f (f d))) = d := by
    have h := (c.facePermutation_exact_four p d).1
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h
  have h₀ := hCount d
  have h₁ := hCount (f d)
  have h₂ := hCount (f (f d))
  have h₃ := hCount (f (f (f d)))
  rw [hCycle] at h₃
  change (if c.repointedDescends r d then (1 : ℤ) else 0) +
    (if c.repointedDescends r (f d) then 1 else 0) +
    (if c.repointedDescends r (f (f d)) then 1 else 0) +
    (if c.repointedDescends r (f (f (f d))) then 1 else 0) = 2
  omega

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
