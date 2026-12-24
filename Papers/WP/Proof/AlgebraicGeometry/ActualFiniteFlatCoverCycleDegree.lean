import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFlatCycleTransfer

/-! A proper finite flat cover with constant rank scales the degrees of actual
zero-cycles by that rank when the cover cycle is assembled from the closed fibres. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Set
open Function.locallyFinsuppWithin

namespace WP.AlgebraicGeometry

universe u
variable {X Y : Scheme.{u}} {K : Type u} [Field K]

/-- Over a proper ground-field scheme, the actual finite flat fibre cycles give a
zero-cycle on the cover pushing forward to the original cycle times the common rank. -/
theorem exists_actualFiniteFlatCoverCycle_pushforward
    (f : X ⟶ Y) [IsFinite f] [Flat f] [CompactSpace Y] (d : ℕ)
    (hd : ∀ y : Y, f.finrank y = d) (c : AlgebraicCycle Y ℤ)
    (hc : ∀ y ∈ Function.support c, IsClosed ({y} : Set Y)) :
    ∃ b : AlgebraicCycle X ℤ, (∀ x ∈ Function.support b, IsClosed ({x} : Set X)) ∧
      actualProperCyclePushforward f b = d • c := by
  classical
  have hfin : (Function.support c).Finite := by
    change (Function.support c.toFun).Finite
    simpa only [univ_inter] using
      c.locallyFiniteSupport.finite_inter_support_of_isCompact isCompact_univ
  let S := hfin.toFinset
  let lift (y : Y) : AlgebraicCycle X ℤ := if hy : IsClosed ({y} : Set Y)
    then Classical.choose (exists_actualFiniteFlatClosedFibreCycle_pushforward f y hy) else 0
  have liftClosed (y : Y) : ∀ x ∈ Function.support (lift y), IsClosed ({x} : Set X) := by
    by_cases hy : IsClosed ({y} : Set Y)
    · simpa [lift, hy] using
        (Classical.choose_spec (exists_actualFiniteFlatClosedFibreCycle_pushforward f y hy)).1
    · simp [lift, hy]
  have liftPush (y : Y) (hy : IsClosed ({y} : Set Y)) :
      actualProperCyclePushforward f (lift y) = single y (f.finrank y : ℤ) := by
    simpa [lift, hy] using
      (Classical.choose_spec (exists_actualFiniteFlatClosedFibreCycle_pushforward f y hy)).2
  let b : AlgebraicCycle X ℤ := ∑ y ∈ S, c y • lift y
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    by_contra hn
    have hz (y : Y) : lift y x = 0 := by
      by_contra h
      exact hn (liftClosed y x h)
    exact hx (by simp [b, hz])
  · simp only [b, map_sum, map_zsmul]
    calc
      ∑ y ∈ S, c y • actualProperCyclePushforward f (lift y) =
          ∑ y ∈ S, d • single y (c y) := by
        apply Finset.sum_congr rfl
        intro y hy
        have hyc : y ∈ Function.support c := by
          change y ∈ hfin.toFinset at hy
          rwa [Set.Finite.mem_toFinset] at hy
        rw [liftPush y (hc y hyc), hd y]
        ext z
        simp only [coe_zsmul, Pi.smul_apply, coe_nsmul, single_apply]
        split_ifs
        · simp [mul_comm]
        · simp
      _ = d • ∑ y ∈ S, single y (c y) := Finset.smul_sum.symm
      _ = d • c := by rw [sum_apply_smul_single_eq_self_on_univ hfin]

/-- The zero-cycle assembled from the fibres has exact degree equal to the original
zero-cycle degree multiplied by the cover's common rank. -/
theorem exists_actualFiniteFlatCoverCycle_scaledDegree
    (f : X ⟶ Y) [IsFinite f] [Flat f] (p : Y ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (d : ℕ) (hd : ∀ y : Y, f.finrank y = d) (c : AlgebraicCycle Y ℤ)
    (hc : ∀ y ∈ Function.support c, IsClosed ({y} : Set Y)) :
    ∃ b : AlgebraicCycle X ℤ, (∀ x ∈ Function.support b, IsClosed ({x} : Set X)) ∧
      actualProperCyclePushforward f b = d • c ∧
      actualProperCycleDegree (f ≫ p) b = (d : ℤ) * actualProperCycleDegree p c := by
  let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨b, hb, hpush⟩ := exists_actualFiniteFlatCoverCycle_pushforward f d hd c hc
  refine ⟨b, hb, hpush, ?_⟩
  rw [← actualProperCycleDegree_pushforward, hpush, map_nsmul, nsmul_eq_mul]

end WP.AlgebraicGeometry
