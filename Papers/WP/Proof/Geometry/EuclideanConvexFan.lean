import Papers.WP.Proof.Geometry.ConvexFanDisjoint

noncomputable section
open Set

namespace WP.Geometry.EuclideanConvexFan

/-- The actual triangle with the first vertex and two adjacent subsequent vertices.
The numerical lower bound only ensures that the displayed indices exist. -/
def polygonFanTriangle {n : ℕ} (p : Fin n → ℂ) (hn : 3 ≤ n) (i : Fin (n - 2)) : Set ℂ :=
  convexHull ℝ {p ⟨0, by omega⟩, p ⟨i.val + 1, by omega⟩, p ⟨i.val + 2, by omega⟩}

theorem polygon_convexHull_eq_fan {n : ℕ} (p : Fin n → ℂ) (hn : 3 ≤ n)
    (hp : StrictConvexCycle p) :
    convexHull ℝ (range p) = ⋃ i : Fin (n - 2), polygonFanTriangle p hn i := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have he : n = m + 3 := by omega
  clear hm
  subst n
  ext z
  constructor
  · intro hz
    rw [convexHull_eq_fan hp] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨⟨i.val, by omega⟩, ?_⟩
    simpa [polygonFanTriangle, fanTriangle, Fin.succ, Fin.castSucc, Nat.add_assoc] using hi
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    let j : Fin (m + 1) := ⟨i.val, by omega⟩
    apply fan_subset_convexHull p j
    simpa [polygonFanTriangle, fanTriangle, Fin.succ, Fin.castSucc, Nat.add_assoc, j] using hi

theorem polygon_fan_interiors_pairwise_disjoint {n : ℕ} (p : Fin n → ℂ) (hn : 3 ≤ n)
    (hp : StrictConvexCycle p) :
    Pairwise (fun i j : Fin (n - 2) =>
      Disjoint (interior (polygonFanTriangle p hn i)) (interior (polygonFanTriangle p hn j))) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have he : n = m + 3 := by omega
  clear hm
  subst n
  intro i j hij
  let i' : Fin (m + 1) := ⟨i.val, by omega⟩
  let j' : Fin (m + 1) := ⟨j.val, by omega⟩
  have hne : i' ≠ j' := by
    intro heq
    apply hij
    apply Fin.ext
    exact congrArg Fin.val heq
  simpa [polygonFanTriangle, fanTriangle, Fin.succ, Fin.castSucc, Nat.add_assoc, i', j'] using
    fan_interiors_pairwise_disjoint hp hne

/-- The opposite orientation has the same strict supporting-edge condition. -/
def StrictConvexCycleClockwise {n : ℕ} (p : Fin n → ℂ) : Prop :=
  ∀ i j, j ≠ i → j ≠ finRotate n i → orient (p i) (p (finRotate n i)) (p j) < 0

theorem orient_conj (a b c : ℂ) :
    orient (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) = -orient a b c := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

theorem clockwise_conj {n : ℕ} {p : Fin n → ℂ} (hp : StrictConvexCycleClockwise p) :
    StrictConvexCycle (fun i => starRingEnd ℂ (p i)) := by
  intro i j h₁ h₂
  rw [orient_conj]
  exact neg_pos.mpr (hp i j h₁ h₂)

theorem conj_image_convexHull (S : Set ℂ) :
    (starRingEnd ℂ) '' convexHull ℝ S = convexHull ℝ ((starRingEnd ℂ) '' S) :=
  Complex.conjLIE.toLinearMap.image_convexHull S

theorem conj_image_fan {n : ℕ} (p : Fin n → ℂ) (hn : 3 ≤ n) (i : Fin (n - 2)) :
    (starRingEnd ℂ) '' polygonFanTriangle p hn i =
      polygonFanTriangle (fun j => starRingEnd ℂ (p j)) hn i := by
  simp only [polygonFanTriangle, conj_image_convexHull, image_insert_eq, image_singleton]

theorem polygon_convexHull_eq_fan_clockwise {n : ℕ} (p : Fin n → ℂ) (hn : 3 ≤ n)
    (hp : StrictConvexCycleClockwise p) :
    convexHull ℝ (range p) = ⋃ i : Fin (n - 2), polygonFanTriangle p hn i := by
  apply Complex.conjLIE.injective.image_injective
  change (starRingEnd ℂ) '' convexHull ℝ (range p) =
    (starRingEnd ℂ) '' ⋃ i : Fin (n - 2), polygonFanTriangle p hn i
  rw [conj_image_convexHull, ← range_comp, image_iUnion]
  simp_rw [conj_image_fan]
  exact polygon_convexHull_eq_fan (fun j => starRingEnd ℂ (p j)) hn (clockwise_conj hp)

theorem polygon_fan_interiors_pairwise_disjoint_clockwise {n : ℕ}
    (p : Fin n → ℂ) (hn : 3 ≤ n) (hp : StrictConvexCycleClockwise p) :
    Pairwise (fun i j : Fin (n - 2) =>
      Disjoint (interior (polygonFanTriangle p hn i)) (interior (polygonFanTriangle p hn j))) := by
  intro i j hij
  apply Disjoint.of_image (f := starRingEnd ℂ)
  have he (k : Fin (n - 2)) :
      (starRingEnd ℂ) '' interior (polygonFanTriangle p hn k) =
        interior (polygonFanTriangle (fun r => starRingEnd ℂ (p r)) hn k) := by
    calc
      _ = interior ((starRingEnd ℂ) '' polygonFanTriangle p hn k) :=
        Complex.conjLIE.toHomeomorph.image_interior _
      _ = _ := congrArg interior (conj_image_fan p hn k)
  rw [he i, he j]
  exact polygon_fan_interiors_pairwise_disjoint (fun r => starRingEnd ℂ (p r)) hn
    (clockwise_conj hp) hij

end WP.Geometry.EuclideanConvexFan
