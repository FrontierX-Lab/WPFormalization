import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPPolygonDiskRadial
import Papers.WP.Proof.Topology.CanonicalOrientableDiskAttachment

/-! The radial deformation descends to the original marked polygon. -/

noncomputable section

namespace WP.Topology.CanonicalOrientableEuler

open LeanEval.Topology.ClassificationOfSurfaces
open Set Metric

/-- The marked center in the original closed orientable polygon. -/
def actualClosedPolygonCenter (p : ℕ) : Model p 0 :=
  Quot.mk (OrientableRel p 0) (⟨0, by simp⟩ : Complex.ClosedUnitDisc)

/-- The same radial deformation descends across all original boundary side pairings. -/
def actualClosedPolygonRadial (p : ℕ) (hp : 1 ≤ p) (t : unitInterval) : Model p 0 → Model p 0 :=
  Quot.lift (fun z => Quot.mk (OrientableRel p 0) (actualPolygonDiskRadial t z)) (by
    intro x y he
    have h : Quot.mk (OrientableRel p 0) x = Quot.mk _ y := Quot.sound he
    by_cases hx : ‖x.val‖ < 1
    · have e := quotient_interior_injective p 0 (.inl hp) x y hx h
      rw [e]
    · have hB : ‖x.val‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp x.property) (le_of_not_gt hx)
      have hSkel : Quot.mk (OrientableRel p 0) y ∈ skeleton p 0 := by
        rw [← h]
        exact (quotient_mem_skeleton p 0 (.inl hp) x).2 hB
      have hY := (quotient_mem_skeleton p 0 (.inl hp) y).1 hSkel
      rw [actualPolygonDiskRadial_boundary t x hB, actualPolygonDiskRadial_boundary t y hY]
      exact h)

theorem actualClosedPolygonRadial_at_zero (p : ℕ) (hp : 1 ≤ p) (x : Model p 0) :
    actualClosedPolygonRadial p hp 0 x = x := by
  induction x using Quot.ind with
  | _ z =>
    change Quot.mk _ (actualPolygonDiskRadial 0 z) = Quot.mk _ z
    rw [actualPolygonDiskRadial_at_zero]

theorem actualClosedPolygonRadial_keeps_graph (p : ℕ) (hp : 1 ≤ p)
    (t : unitInterval) (x : Model p 0) (hx : x ∈ skeleton p 0) :
    actualClosedPolygonRadial p hp t x = x := by
  induction x using Quot.ind with
  | _ z =>
    have hz := (quotient_mem_skeleton p 0 (.inl hp) z).1 hx
    change Quot.mk _ (actualPolygonDiskRadial t z) = Quot.mk _ z
    rw [actualPolygonDiskRadial_boundary t z hz]

theorem actualClosedPolygonRadial_at_one_mem_graph (p : ℕ) (hp : 1 ≤ p)
    (x : Model p 0) (hx : x ≠ actualClosedPolygonCenter p) :
    actualClosedPolygonRadial p hp 1 x ∈ skeleton p 0 := by
  induction x using Quot.ind with
  | _ z =>
    have hz : z.val ≠ 0 := by
      intro he
      apply hx
      exact congrArg (Quot.mk (OrientableRel p 0)) (Subtype.ext he)
    change Quot.mk _ (actualPolygonDiskRadial 1 z) ∈ skeleton p 0
    exact (quotient_mem_skeleton p 0 (.inl hp) _).2 (actualPolygonDiskRadial_at_one_norm z hz)

theorem actualClosedPolygonRadial_avoids_center (p : ℕ) (hp : 1 ≤ p)
    (t : unitInterval) (x : Model p 0) (hx : x ≠ actualClosedPolygonCenter p) :
    actualClosedPolygonRadial p hp t x ≠ actualClosedPolygonCenter p := by
  induction x using Quot.ind with
  | _ z =>
    have hz : z.val ≠ 0 := by
      intro he
      apply hx
      exact congrArg (Quot.mk (OrientableRel p 0)) (Subtype.ext he)
    intro hq
    let c : Complex.ClosedUnitDisc := ⟨0, by simp⟩
    have hc : ‖c.val‖ < 1 := by simp [c]
    have he := quotient_interior_injective p 0 (.inl hp) c (actualPolygonDiskRadial t z) hc hq.symm
    exact actualPolygonDiskRadial_nonzero t z hz
      ((congrArg (fun w : Complex.ClosedUnitDisc => w.val) he).symm)

end WP.Topology.CanonicalOrientableEuler
