import Papers.WP.Proof.Topology.ActualMarkedCoreCanonicalCircles
import Papers.WP.Proof.Topology.PeriodCircleLoopTransport
import Papers.WP.Proof.Topology.IntegralBoundaryRouting

/-! Orientation of a genuine marked period under the exact standard cuff map. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open FundamentalGroup unitInterval
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.Topology.CanonicalOrientableBoundary

/-- The original canonical cuff parameter, with codomain the whole model. -/
def freeCircleContinuousMap (p b : ℕ) (hp : 1 ≤ p ∨ 1 ≤ b) (j : Fin b) :
    C(AddCircle (1 : ℝ), Quot (OrientableRel p b)) :=
  ⟨fun u => (freeCircleHomeomorph p b hp j u).val,
    continuous_subtype_val.comp (freeCircleHomeomorph p b hp j).continuous⟩

theorem freeCircleContinuousMap_zero (p b : ℕ) (hp : 1 ≤ p ∨ 1 ≤ b) (j : Fin b) :
    freeCircleContinuousMap p b hp j 0 = freeArc p b j 0 := by
  simpa [freeCircleContinuousMap] using freeCircleHomeomorph_period_parameter p b hp j (0 : I)

/-- The literal normalized circle period maps to the actual canonical
free-side loop. -/
theorem freeCircleContinuousMap_period_class (p b : ℕ) (hp : 1 ≤ p ∨ 1 ≤ b) (j : Fin b) :
    FundamentalGroup.mapOfEq (freeCircleContinuousMap p b hp j)
      (freeCircleContinuousMap_zero p b hp j)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodCircleLoop 1 0))) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (canonicalBoundaryLoop p b hp j)) := by
  let F := freeCircleContinuousMap p b hp j
  let h := freeCircleContinuousMap_zero p b hp j
  have he : ((periodCircleLoop 1 0).map F.continuous).cast h.symm h.symm =
      canonicalBoundaryLoop p b hp j := by
    apply Path.ext
    funext t
    change (freeCircleHomeomorph p b hp j ((0 + 1 * t.val : ℝ) : AddCircle (1 : ℝ))).val = _
    rw [one_mul,zero_add]
    exact freeCircleHomeomorph_period_parameter p b hp j t
  rw [FundamentalGroup.mapOfEq_apply,←Path.Homotopic.Quotient.mk_map,
    ←Path.Homotopic.Quotient.mk_cast,he]

/-- If the same marked circle and the same canonical cuff are related
by a homeomorphism, their once-traversed based classes agree up to sign. -/
theorem marked_period_to_canonical_cuff (p b : ℕ) (hp : 1 ≤ p ∨ 1 ≤ b) (j : Fin b)
    {r : ℝ} (hr : r ≠ 0) (E : AddCircle (1 : ℝ) ≃ₜ AddCircle r)
    (s : ℝ) (hs : E 0 = (s : AddCircle r)) :
    let H : C(AddCircle r, AddCircle (1 : ℝ)) := ⟨E.symm,E.symm.continuous⟩
    let F := (freeCircleContinuousMap p b hp j).comp H
    let h₀ : F (s : AddCircle r) = freeArc p b j 0 :=
      (congrArg (freeCircleContinuousMap p b hp j)
        (E.symm_apply_eq.mpr hs.symm)).trans (freeCircleContinuousMap_zero p b hp j)
    ∃ u : ℤ, IsUnit u ∧
      FundamentalGroup.mapOfEq F h₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodCircleLoop r s))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (canonicalBoundaryLoop p b hp j)) ^ u := by
  let H : C(AddCircle r, AddCircle (1 : ℝ)) := ⟨E.symm,E.symm.continuous⟩
  let G := freeCircleContinuousMap p b hp j
  let hH : H (s : AddCircle r) = 0 := E.symm_apply_eq.mpr hs.symm
  let hG := freeCircleContinuousMap_zero p b hp j
  have hH' : E.symm (s : AddCircle r) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_zero]
    exact hH
  obtain ⟨u,hu,hU⟩ := periodCircleHomeomorph_preserves_generator_up_to_sign
    hr (one_ne_zero : (1 : ℝ) ≠ 0) E.symm s 0 hH'
  rw [Hatcher.fundamentalGroupMulEquivOfHomotopyEquivOfEq_apply] at hU
  change FundamentalGroup.mapOfEq H hH
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodCircleLoop r s))) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodCircleLoop 1 0)) ^ u at hU
  refine ⟨u,hu,?_⟩
  change FundamentalGroup.mapOfEq (G.comp H) ((congrArg G hH).trans hG) _ = _
  rw [mapOfEq_comp_eq H G hH hG,MonoidHom.comp_apply,hU,map_zpow,freeCircleContinuousMap_period_class]

end WP.Topology.CanonicalOrientableBoundary
