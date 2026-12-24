import Papers.WP.Proof.AlgebraicGeometry.ActualDisjointClosedMarkingIdeals
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshCoefficientLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshOrder

/-! Vanishing on an entire marking divisor at a local test ring detects a single marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.MarkTest

variable {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A] {ι : Type} [Finite ι]

theorem local_factor (J : ι → Ideal R) (e : R →+* A)
    (hc : Pairwise fun i j => IsCoprime (J i) (J j))
    (h : (⨅ i, J i) ≤ RingHom.ker e) : ∃ i, J i ≤ RingHom.ker e := by
  classical
  let _ := Fintype.ofFinite ι
  have eq : (∏ i, J i) = ⨅ i, J i := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (J := J) (fun _ _ _ _ hij => hc hij)
  rw [← eq] at h
  have he : (∏ i, Ideal.map e (J i)) = ⊥ := by
    have hm (s : Finset ι) : (∏ i ∈ s, Ideal.map e (J i)) = Ideal.map e (∏ i ∈ s, J i) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top,
                      Ideal.one_eq_top, Ideal.map_top]
      | insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, ih, Ideal.map_mul]
    rw [hm, eq_bot_iff, Ideal.map_le_iff_le_comap]
    exact h
  have hi : ∃ i, Ideal.map e (J i) ≠ ⊤ := by
    by_contra! H
    have hw (i : ι) : Ideal.map e (J i) = 1 := (H i).trans Ideal.one_eq_top.symm
    simp only [hw, Finset.prod_const_one] at he
    rw [Ideal.one_eq_top] at he
    exact top_ne_bot he
  obtain ⟨i, hi⟩ := hi
  have hall (j : ι) (hj : j ≠ i) : Ideal.map e (J j) = ⊤ := by
    by_contra hn
    have h₁ := IsLocalRing.le_maximalIdeal hi
    have h₂ := IsLocalRing.le_maximalIdeal hn
    have hw := sup_le h₁ h₂
    rw [← Ideal.map_sup, Ideal.isCoprime_iff_sup_eq.mp (hc hj.symm), Ideal.map_top] at hw
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_unique hw)
  refine ⟨i, ?_⟩
  change J i ≤ Ideal.comap e ⊥
  rw [← Ideal.map_le_iff_le_comap]
  rw [Finset.prod_eq_single i (fun j _ hj => (hall j hj).trans Ideal.one_eq_top.symm)
    (by simp)] at he
  exact he.le

end WP.AlgebraicGeometry.MarkedCurves.Deligne.MarkTest
