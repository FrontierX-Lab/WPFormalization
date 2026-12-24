import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointPairing

/-! The actual dual move in a split successor face has nonincreasing
lower distance. Equality follows the original rotation in reverse. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)
variable (r : Option V)

local notation "D" => Dart n
local notation "F" => c.facePermutation p
local notation "R" => c.vertexRotation p
local notation "G" => c.contour.successorGraph
local notation "Down" => c.repointedDescends r
local notation "DD" => RepointedDescendingDart c r

private theorem flip_flip (d : D) : dartFlip (dartFlip d) = d := (dartFlip : Equiv.Perm D).left_inv d

private theorem flip_not_descending (d : DD) : ¬ Down (dartFlip d.val) := by
  have h := d.property
  intro h'
  unfold repointedDescends at h h'
  rw [flip_flip] at h'
  omega

private theorem faceCycle (d : D) : F (F (F (F d))) = d := by
  simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using
    (c.facePermutation_exact_four p d).1

private theorem faceStep (d : D) : c.dartVertex (F d) = c.dartVertex (dartFlip d) :=
  c.facePermutation_moves_to_endpoint p d

private theorem ascStep (d : D) (hd : ¬ Down d) :
    (G).dist (c.dartVertex d) r + 1 = (G).dist (c.dartVertex (F d)) r := by
  have hAdj := (c.adjacent_iff_exists_dart _ _).mpr ⟨d,rfl,rfl⟩
  rw [faceStep c p d]
  exact (c.repointed_distance_step r _ _ hAdj).resolve_left hd

private def dualNextRaw (d : DD) : D := by
  classical
  let a := dartFlip d.val
  exact if Down (F (F (F a))) then F (F (F a)) else F (F a)

private theorem dualNextRaw_descends (d : DD) : Down (dualNextRaw c p r d) := by
  classical
  let a := dartFlip d.val
  have ha : ¬ Down a := flip_not_descending c r d
  by_cases h₃ : Down (F (F (F a)))
  · simpa only [dualNextRaw,a,if_pos h₃] using h₃
  · have h₂ : Down (F (F a)) := by
      by_contra hn
      have h := c.repointed_face_descent_count p r a
      change (if Down a then (1 : ℤ) else 0) + (if Down (F a) then 1 else 0) +
        (if Down (F (F a)) then 1 else 0) + (if Down (F (F (F a))) then 1 else 0) = 2 at h
      rw [if_neg ha,if_neg hn,if_neg h₃] at h
      split at h <;> omega
    simpa only [dualNextRaw,a,if_neg h₃] using h₂

/-- Cross the current descending edge and take the preceding descending
edge of the same split face in the actual successor map. -/
def dualNext (d : DD) : DD :=
  ⟨dualNextRaw c p r d,dualNextRaw_descends c p r d⟩

/-- The distance of the lower endpoint of the oriented crossing. -/
def dualLow (d : DD) : ℕ := (G).dist (c.dartVertex (dartFlip d.val)) r

/-- The original dual move can only lower the lower endpoint's label.
At equality, it follows the inverse original rotation of that endpoint. -/
theorem dualNext_low_and_rotation (d : DD) :
    let e := dualNext c p r d
    dualLow c r e ≤ dualLow c r d ∧
      (dualLow c r e = dualLow c r d →
        dartFlip e.val = (R).symm (dartFlip d.val)) := by
  classical
  intro e
  let a := dartFlip d.val
  let b := dualNextRaw c p r d
  have hRead : e.val = b := rfl
  have hLow : dualLow c r e = (G).dist (c.dartVertex (F b)) r := by
    rw [dualLow,hRead,faceStep c p]
  change _ ≤ (G).dist (c.dartVertex a) r ∧
    (_ = (G).dist (c.dartVertex a) r → dartFlip e.val = (R).symm a)
  rw [hLow]
  by_cases h₃ : Down (F (F (F a)))
  · have hB : b = F (F (F a)) := by simp only [b,dualNextRaw,a,if_pos h₃]
    have hEnd : F b = a := by rw [hB,faceCycle c p]
    rw [hEnd]
    refine ⟨le_rfl,fun _ => ?_⟩
    apply (R).injective
    rw [Equiv.apply_symm_apply,hRead]
    exact hEnd
  · have hB : b = F (F a) := by simp only [b,dualNextRaw,a,if_neg h₃]
    have ha := ascStep c p r (F (F (F a))) h₃
    rw [faceCycle c p a] at ha
    rw [hB]
    omega

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
