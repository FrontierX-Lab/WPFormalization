import Papers.WP.Proof.Spectral.Joint.RankedLowModes

/-! The actual eigenvectors with one-based ranks, including ties. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualLowFamily

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

def rankedVector (j : ℕ) : ActualPDE.L2Space Γ :=
  if hj : 1 ≤ j ∧ j ≤ Fintype.card (FullIndex Γ hG) then
    modeVector Γ hG (1 / 4) (rankedIndex Γ hG ⟨j - 1, by omega⟩)
  else 0

theorem rankedVector_at (i : Fin (Fintype.card (FullIndex Γ hG))) :
    rankedVector Γ hG (i.val + 1) =
      modeVector Γ hG (1 / 4) (rankedIndex Γ hG i) := by
  unfold rankedVector
  rw [dite_eq_left (by omega)]
  rfl

theorem rankedVector_mem {j : ℕ} {x : ℝ} (hj : rankedValue Γ hG j = some x) :
    rankedVector Γ hG j ∈ eigenspace (ActualOperator.laplacian Γ hG) x := by
  obtain ⟨i,rfl,rfl⟩ := (rankedValue_eq_iff Γ hG j x).mp hj
  rw [rankedVector_at]
  exact modeVector_mem Γ hG _ _

theorem rankedVector_inner {i j : ℕ} {x y : ℝ} (hi : rankedValue Γ hG i = some x)
    (hj : rankedValue Γ hG j = some y) :
    inner ℂ (rankedVector Γ hG i) (rankedVector Γ hG j) = if i = j then 1 else 0 := by
  obtain ⟨a,rfl,rfl⟩ := (rankedValue_eq_iff Γ hG i x).mp hi
  obtain ⟨b,rfl,rfl⟩ := (rankedValue_eq_iff Γ hG j y).mp hj
  rw [rankedVector_at, rankedVector_at]
  have ho := (modeVector_orthonormal Γ hG (1 / 4)).comp
    (rankedIndex Γ hG) (rankedIndex Γ hG).injective
  simpa only [Function.comp_apply, Nat.add_right_cancel_iff, Fin.val_inj] using
    (orthonormal_iff_ite.mp ho a b)

/-- Reindexing a fixed-energy expansion by its distinct, positive ranks keeps
the coefficients finitely supported and preserves the energy of every term. -/
theorem ranked_expansion {ell : ℝ} {x : ActualPDE.L2Space Γ}
    (hx : x ∈ Submodule.span ℂ (range
      (fun i : {i : FullIndex Γ hG // modeEnergy Γ hG (1/4) i = ell} =>
        modeVector Γ hG (1/4) i.val))) :
    ∃ c : ℕ →₀ ℂ, (∀ j ∈ c.support, rankedValue Γ hG j = some ell) ∧
      ∑ j ∈ c.support, c j • rankedVector Γ hG j = x := by
  let I := {i : FullIndex Γ hG // modeEnergy Γ hG (1/4) i = ell}
  let p : I ↪ ℕ := ⟨fun i => ((rankedIndex Γ hG).symm i.val).val + 1, by
    intro i j h
    exact Subtype.ext ((rankedIndex Γ hG).symm.injective (Fin.ext (Nat.succ.inj h)))⟩
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  refine ⟨d.embDomain p, ?_, ?_⟩
  · intro j hj
    rw [Finsupp.support_embDomain] at hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    refine (rankedValue_eq_iff Γ hG _ _).mpr ⟨(rankedIndex Γ hG).symm i.val, rfl, ?_⟩
    simpa only [rankedEnergy, Equiv.apply_symm_apply] using i.property
  · change ((d.embDomain p).sum fun j a => a • rankedVector Γ hG j) = x
    rw [Finsupp.sum_embDomain]
    have hv (i : I) : rankedVector Γ hG (p i) = modeVector Γ hG (1/4) i.val := by
      change rankedVector Γ hG (((rankedIndex Γ hG).symm i.val).val + 1) = _
      rw [rankedVector_at, Equiv.apply_symm_apply]
    simpa only [hv] using hd

end WP.V5.Spectral.ActualLowFamily
