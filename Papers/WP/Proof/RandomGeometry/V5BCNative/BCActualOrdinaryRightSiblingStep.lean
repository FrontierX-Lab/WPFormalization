import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingWalk
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootActualKestenSpine

/-! The original ordered marked child gives one occurrence of each
possible number of right siblings at a fixed arity. -/

noncomputable section
set_option autoImplicit false

open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot CutRootComparison WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryRootBlackSlotFintype

/-- The true ordered black ports enumerate the numbers of right siblings
in reverse, each exactly once. -/
theorem ordinaryRootRightSiblingCount_sum (p : OrdinaryRootTag) (f : ℕ → ℝ≥0∞) :
    (∑ j : OrdinaryRootBlackSlot p.1 p.2, f (ordinaryRootRightSiblingCount p j)) =
      ∑ i : Fin (ordinaryRootBlackOrder p).length, f i.val := by
  rw [← (ordinaryRootBlackOrderEquiv p).sum_comp (fun j => f (ordinaryRootRightSiblingCount p j)),
    ← Equiv.sum_comp (Fin.revPerm (n := (ordinaryRootBlackOrder p).length))
      (fun i : Fin (ordinaryRootBlackOrder p).length => f i.val)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ordinaryRootRightSiblingCount, Equiv.symm_apply_apply, Fin.revPerm_apply]
  congr 1

/-- Unnormalized root-slot sum evaluated against the genuine, weighted
angular patches and actual ordered black child slots. -/
def actualOrdinaryRightSiblingOneStepMass (f : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' p : OrdinaryRootTag,
    (patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)) *
      ∑ j : OrdinaryRootBlackSlot p.1 p.2, f (ordinaryRootRightSiblingCount p j)

/-- Group the actual one-step mass by the original arity weights. -/
theorem actualOrdinaryRightSiblingOneStepMass_eq_arity (f : ℕ → ℝ≥0∞) :
    actualOrdinaryRightSiblingOneStepMass f =
      ∑' k : ℕ, rawOffspringWeight k * ∑ i : Fin k, f i.val := by
  classical
  unfold actualOrdinaryRightSiblingOneStepMass
  simp_rw [ordinaryRootRightSiblingCount_sum]
  let arity (p : OrdinaryRootTag) := (ordinaryRootBlackOrder p).length
  let mass (p : OrdinaryRootTag) :=
    patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)
  let test (k : ℕ) := ∑ i : Fin k, f i.val
  have hMass (k : ℕ) : (∑' p, if arity p = k then mass p else 0) = rawOffspringWeight k := by
    simpa only [arity, mass, ordinaryRootBlackOrder_length] using ordinaryRootTag_mass_at_arity k
  change (∑' p, mass p * test (arity p)) = ∑' k, rawOffspringWeight k * test k
  calc
    (∑' p, mass p * test (arity p)) =
        ∑' p, ∑' k, (if arity p = k then mass p else 0) * test k := by
      apply tsum_congr
      intro p
      rw [tsum_eq_single (arity p)]
      · simp
      · intro k hk
        simp [Ne.symm hk]
    _ = ∑' k, ∑' p, (if arity p = k then mass p else 0) * test k := ENNReal.tsum_comm
    _ = ∑' k, rawOffspringWeight k * test k := by
      apply tsum_congr
      intro k
      rw [ENNReal.tsum_mul_right, hMass]

/-- Criticality gives total mass one on the actual weighted slots. -/
theorem actualOrdinaryRightSiblingOneStepMass_one :
    actualOrdinaryRightSiblingOneStepMass (fun _ => 1) = 1 := by
  rw [actualOrdinaryRightSiblingOneStepMass_eq_arity]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  simpa only [mul_comm] using original_ordinary_offspring_mean_one

end WP.V5.Brownian.BC.OrdinaryOffspring
