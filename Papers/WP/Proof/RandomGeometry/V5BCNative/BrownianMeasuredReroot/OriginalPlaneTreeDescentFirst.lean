import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDescentScale
import Batteries.Tactic.OpenPrivate

/-! The canonical route in the new sample takes the first corner of
each lower label, before one final step to the distinguished point. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann Boltzmann.Width
open private CyclicLabelledContour.exists_walk_to_first_corner_at_level from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourSuccessor

def firstLevel {V : Type} (c : CyclicLabelledContour V) (i : ℕ) (v : Option V) : Prop :=
  ∃ a, v = some (c.corner a) ∧ c.label (c.corner a) = -(i : ℤ) ∧
    ∀ b < a, -(i : ℤ) < c.label (c.corner b)

variable {V : Type} {c : CyclicLabelledContour V} {i j : ℕ} {v w : Option V}

theorem firstLevel_dist (hi : firstLevel c i v) (hj : firstLevel c j w) (he : i ≤ j) :
    c.successorGraph.dist v w ≤ j - i := by
  obtain ⟨a, rfl, ha, ha'⟩ := hi
  obtain ⟨b, rfl, hb, hb'⟩ := hj
  have hab : a ≤ b := by
    by_contra! hh
    have := ha' b hh
    omega
  obtain ⟨p, hp⟩ := CyclicLabelledContour.exists_walk_to_first_corner_at_level c a b hab
    (fun t _ ht => by rw [hb]; exact hb' _ ht)
  rw [ha, hb] at hp
  have := c.successorGraph.dist_le p
  omega

variable (n : ℕ) (y : Input n)
local notation "C" => FiniteLabelledContour.contour
  (originalPlaneLabelledTreeContour (Nat.succ_pos n) (Prod.fst (Sigma.fst y)))

def firstRoute (γ : ℕ → y.1.Point) : Prop :=
  (∀ i < rootSteps n y, firstLevel (C) i (γ i)) ∧ γ (rootSteps n y) = none

theorem step_root_corner : readVertex n y 0 = some ((C).corner 0) := by
  have h : (slot (n + 1) 0).val = 0 := by
    change ⌊((2 * (n + 1) : ℕ) : ℝ) * 0⌋₊ = 0
    rw [mul_zero, Nat.floor_zero]
  change some ((C).corner (slot (n + 1) 0).val) = _
  rw [h]

theorem root_corner_label : (C).label ((C).corner 0) = 0 := by
  have h := (tracks_contour (Nat.succ_pos n) y.1.1 0 (by rw [Width.sites_size]; omega)).1
  rw [Nat.zero_add, Width.sites_first] at h
  exact h

theorem depth_min : (rootSteps n y : ℤ) = 1 - (C).minimum := by
  rw [rootSteps, step_root_corner]
  change ((C).successorGraph.dist _ none : ℤ) = _
  rw [(C).successorGraph_dist_point, root_corner_label]
  ring

theorem rootSteps_pos : 0 < rootSteps n y := by
  have h := (C).minimum_le ((C).corner 0)
  rw [root_corner_label] at h
  have := depth_min n y
  omega

theorem exists_firstRoute : ∃ γ, firstRoute n y γ := by
  classical
  have h (i : ℕ) : ∃ v : y.1.Point, (i < rootSteps n y → firstLevel (C) i v) ∧
      (rootSteps n y ≤ i → v = none) := by
    by_cases hi : i < rootSteps n y
    · by_cases h₀ : i = 0
      · subst i
        exact ⟨some ((C).corner 0), fun _ => ⟨0, rfl, by simpa using root_corner_label n y,
          fun b hb => by omega⟩, fun h => (hi.not_ge h).elim⟩
      have hd := depth_min n y
      obtain ⟨a, _, ha, hb⟩ := (C).exists_first_corner_at_level 0 (-(i : ℤ)) (by omega)
        (by rw [root_corner_label]; omega)
      exact ⟨some ((C).corner a), fun _ => ⟨a, rfl, ha, fun b => hb b (Nat.zero_le _)⟩,
        fun h => (hi.not_ge h).elim⟩
    · exact ⟨none, fun h => (hi h).elim, fun _ => rfl⟩
  choose γ hγ using h
  exact ⟨γ, fun i hi => (hγ i).1 hi, (hγ _).2 le_rfl⟩

theorem firstRoute_route {γ : ℕ → y.1.Point} (h : firstRoute n y γ) :
    route (stepDist n y) (readVertex n y 0) none γ := by
  refine ⟨?_, h.2, ?_⟩
  · obtain ⟨a, ha, _, he⟩ := h.1 _ (rootSteps_pos n y)
    have h₀ : a = 0 := by
      by_contra! hn
      have hh := he 0 (by omega)
      rw [root_corner_label] at hh
      omega
    rw [ha, h₀, step_root_corner]
  intro i j hij hj
  change j ≤ rootSteps n y at hj
  rcases hj.eq_or_lt with rfl | hj
  · rw [h.2]
    rcases hij.eq_or_lt with rfl | hi
    · rw [h.2, stepDist, SimpleGraph.dist_self]
      omega
    obtain ⟨a, ha, he, _⟩ := h.1 i hi
    rw [ha]
    change (C).successorGraph.dist (some ((C).corner a)) none ≤ _
    have h₀ := (C).successorGraph_dist_point ((C).corner a)
    have h₁ := depth_min n y
    omega
  exact firstLevel_dist (h.1 _ (hij.trans_lt hj)) (h.1 _ hj) hij

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
