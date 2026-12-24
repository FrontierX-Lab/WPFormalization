import Papers.WP.Proof.Topology.PeriodicPath.PeriodicPathContinuity

noncomputable section
open Set

namespace WP.Topology.PeriodicPathLift

variable {X Y : Type*} [TopologicalSpace X]

/-- Invariance under one homeomorphism implies invariance under every positive
and negative iterate. No topology or continuity is needed on the target. -/
theorem projection_zpow (T : X ≃ₜ X) (q : X → Y) (hq : ∀ x, q (T x) = q x)
    (n : ℤ) (x : X) : q ((T ^ n) x) = q x := by
  have hinv (x : X) : q (T.symm x) = q x := by
    simpa only [T.apply_symm_apply] using (hq (T.symm x)).symm
  induction n using Int.induction_on generalizing x with
  | zero => simp only [zpow_zero, Homeomorph.one_apply]
  | succ n ih =>
    rw [zpow_add, zpow_one, Homeomorph.mul_apply, ih, hq]
  | pred n ih =>
    rw [zpow_sub, zpow_one, Homeomorph.mul_apply, ih, Homeomorph.inv_apply, hinv]

/-- The projection of every point of the whole extended line is the original
path's projection at its actual fractional parameter. -/
theorem periodicExtension_projection (T : X ≃ₜ X) (F : C(unitInterval, X))
    (hF : F 1 = T (F 0)) (q : X → Y) (hq : ∀ x, q (T x) = q x) (t : ℝ) :
    q (periodicExtension T F hF t) = q (F (fractionParameter t)) :=
  projection_zpow T q hq _ _

/-- Exact projected range in the canonical half-open parameter interval. -/
theorem periodicExtension_projected_range_Ico (T : X ≃ₜ X) (F : C(unitInterval, X))
    (hF : F 1 = T (F 0)) (q : X → Y) (hq : ∀ x, q (T x) = q x) :
    Set.range (fun t : ℝ => q (periodicExtension T F hF t)) =
      (fun t : unitInterval => q (F t)) '' Ico (0 : unitInterval) 1 := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨fractionParameter t, fractionParameter_mem_Ico t,
      (periodicExtension_projection T F hF q hq t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.val, congrArg q (periodicExtension_on_unit T F hF t)⟩

/-- The entire extended line projects to exactly the original closed segment
trace, with no additional points arising from integer translates. -/
theorem periodicExtension_projected_range (T : X ≃ₜ X) (F : C(unitInterval, X))
    (hF : F 1 = T (F 0)) (q : X → Y) (hq : ∀ x, q (T x) = q x) :
    Set.range (fun t : ℝ => q (periodicExtension T F hF t)) =
      Set.range (fun t : unitInterval => q (F t)) := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨fractionParameter t, (periodicExtension_projection T F hF q hq t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t.val, congrArg q (periodicExtension_on_unit T F hF t)⟩

/-- Disjoint original projected traces give disjoint actual lifted lines. No
injectivity assumption on either path is needed for this implication. -/
theorem periodicExtension_disjoint_of_projected_traces
    (T U : X ≃ₜ X) (F H : C(unitInterval, X))
    (hF : F 1 = T (F 0)) (hH : H 1 = U (H 0)) (q : X → Y)
    (hqT : ∀ x, q (T x) = q x) (hqU : ∀ x, q (U x) = q x)
    (hd : Disjoint (Set.range (fun t : unitInterval => q (F t)))
      (Set.range (fun t : unitInterval => q (H t)))) :
    Disjoint (Set.range (periodicExtension T F hF)) (Set.range (periodicExtension U H hH)) := by
  apply disjoint_left.mpr
  rintro x ⟨s, rfl⟩ ⟨t, he⟩
  apply disjoint_left.mp hd
  · exact ⟨fractionParameter s, (periodicExtension_projection T F hF q hqT s).symm⟩
  · exact ⟨fractionParameter t,
      (periodicExtension_projection U H hH q hqU t).symm.trans (congrArg q he)⟩

end WP.Topology.PeriodicPathLift
