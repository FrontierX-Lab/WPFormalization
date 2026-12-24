import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakShell

/-! Wedge against a normal differential depends only on the restriction to its kernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


theorem wedge_congr (ζ : E →L[ℝ] ℝ) (F G : Alt d k)
    (h : ∀ v : Fin k → E, (∀ j, ζ (v j) = 0) → F v = G v) :
    realModelOneWedge ζ F = realModelOneWedge ζ G := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  by_cases hz : ∀ i, ζ (v i) = 0
  · simp only [realModelOneWedge_apply, hz, zero_smul, smul_zero]
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  suffices hs : ∀ s : Finset (Fin (k + 1)), ∀ w : Fin (k + 1) → E, ζ (w i) ≠ 0 →
      (∀ j, j ≠ i → j ∉ s → ζ (w j) = 0) →
        realModelOneWedge ζ F w = realModelOneWedge ζ G w from
    hs Finset.univ v hi (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w _ hw
    rw [realModelOneWedge_apply, realModelOneWedge_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · subst j
      rw [h (i.removeNth w) (fun l => hw (i.succAbove l) (Fin.succAbove_ne _ _) (by simp))]
    simp [hw j hij]
  | @insert j s hj ih =>
    intro w hi' hw
    by_cases hji : j = i
    · exact ih w hi' (fun l hli hls => hw l hli (by simp [hji, hli, hls]))
    let t := ζ (w j) / ζ (w i)
    let w' := Function.update w j (w j - t • w i)
    have he (H : Alt d (k + 1)) : H w' = H w := by
      change H.toAlternatingMap (Function.update w j (w j - t • w i)) =
        H.toAlternatingMap w
      rw [AlternatingMap.map_update_sub, Function.update_eq_self, AlternatingMap.map_update_smul,
        AlternatingMap.map_update_self _ _ hji, smul_zero, sub_zero]
    rw [← he, ← he (realModelOneWedge ζ G)]
    refine ih w' (by simpa [w', Ne.symm hji] using hi') ?_
    intro l hli hls
    by_cases hlj : l = j
    · subst l
      simp [w', t, hi']
    simpa [w', hlj] using hw l hli (by simp [hlj, hls])

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
