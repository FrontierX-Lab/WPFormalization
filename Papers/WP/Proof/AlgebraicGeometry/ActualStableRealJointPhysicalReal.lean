import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalGrouped

/-! Finite real census on positive bordered surfaces with a canonical test representation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

open MulAction OrderTrace
variable (hS : ∀ j, 0 < S.L j) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)


def sampleRepresentation (S : Fixed) : S.Reps :=
  (Quot.exists_rep (S.F.chart.symm ⟨(fun _ => 1,fun _ => 0),fun _ => zero_lt_one⟩)).choose

def allAfter (n : ℕ) : Fin n ≃ {j : Fin (n + 1) // j ≠ 0} := by
  let f : Fin n → {j : Fin (n + 1) // j ≠ 0} := fun j => ⟨j.succ,Fin.succ_ne_zero j⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => Fin.succ_injective _ (congrArg Subtype.val h),?_⟩
  rintro ⟨⟨k,hk⟩,h⟩
  cases k with
  | zero => exact (h rfl).elim
  | succ k => exact ⟨⟨k,Nat.lt_of_succ_lt_succ hk⟩,rfl⟩

theorem actualWP_grouped_real {J : Type} [Fintype J] (B : J ≃ {j : Fin S.n // j ≠ i}) :
    (actualWPModuliMeasure S.g S.n S.L Set.univ).toReal =
      (∑ j, (destinationFibre hS hd i σ (B j)).toReal) + (interiorMass hS hd i σ).toReal := by
  have hf := actualWPModuliMeasure_finite S.g S.n S.L S.hs S.hp
  rw [actualWP_grouped_equiv hS hd i σ B] at hf ⊢
  obtain ⟨ha,hb⟩ := ENNReal.add_ne_top.mp hf
  rw [ENNReal.toReal_add ha hb,ENNReal.toReal_sum (ENNReal.sum_ne_top.mp ha)]


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
