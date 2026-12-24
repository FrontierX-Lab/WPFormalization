import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.AllocationScalars

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.SublinearEnvelope
open Set Finset WP.V5.Stage1.StableEnvelope
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ComplementaryAllocation

/-- All signed exponents left after common-x cancellation have size O(m+b).
No large-genus asymptotic, WP realization or desired power bound is assumed. -/
theorem allocation_exponent_bounds (D : ComplementaryAllocation) (hg : 1 ≤ D.g) :
    let N := D.carrierComplexity.toNat+D.blocks
    (-(N : ℝ) ≤ (D.g : ℝ)-(∑ i ∈ D.stableVertices, (D.genus i : ℝ)) ∧
      (D.g : ℝ)-(∑ i ∈ D.stableVertices, (D.genus i : ℝ)) ≤ N) ∧
    (-(N : ℝ) ≤ (complexity D.g 1 : ℝ)-
      (∑ i ∈ D.stableVertices, (complexity (D.genus i) (D.degree i) : ℝ)) ∧
      (complexity D.g 1 : ℝ)-(∑ i ∈ D.stableVertices,
        (complexity (D.genus i) (D.degree i) : ℝ)) ≤ N) ∧
    (-(N : ℝ) ≤ ((∑ i ∈ D.stableVertices, (D.degree i : ℝ))-1)/2 ∧
      ((∑ i ∈ D.stableVertices, (D.degree i : ℝ))-1)/2 ≤ N) := by
  dsimp only
  simp only [Nat.cast_add]
  obtain ⟨hm,hmEq,hgenus,hlo,hhi,hp1,hpk,hbk,_hst⟩ := allocation_scalar_budgets D
  have hmR : (1 : ℝ) ≤ D.carrierComplexity.toNat := by exact_mod_cast hm
  have hb : (1 : ℝ) ≤ D.blocks := by
    exact_mod_cast (show 1 ≤ D.blocks by have hh := D.root.isLt;omega)
  have hh0 : (0 : ℝ) ≤ D.carrierGenus := by positivity
  have ha0 : (0 : ℝ) ≤ D.carrierCusps := by positivity
  have hsig : (0 : ℝ) ≤ D.selfPairs := by positivity
  have hk : (1 : ℝ) ≤ D.slots := by exact_mod_cast D.slots_pos
  have hparent : (complexity D.g 1 : ℝ) = 2*(D.g : ℝ)-1 := by
    have hh : (complexity D.g 1 : ℤ) = 2*(D.g : ℤ)-1 := by unfold complexity;omega
    exact_mod_cast hh
  rw [hgenus,hparent]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

/-- The literal remaining normalization factors cost C^(3(m+b)). All factors
are evaluated at the SAME x and the original kernel first root is retained. -/
theorem allocation_scalePower_bound (D : ComplementaryAllocation) (hg : 1 ≤ D.g)
    (x : ℝ) (hx : x ∈ Ico 0 xCritical) (C : ℝ) (hC : 4 ≤ C)
    (hS : C⁻¹ ≤ sourceAction x ∧ sourceAction x ≤ C)
    (hR : C⁻¹ ≤ sourceRho x ∧ sourceRho x ≤ C) :
    (∏ i ∈ D.stableVertices, scalePower (D.genus i) (D.degree i) x) /
      scalePower D.g 1 x ≤ C^(3*(D.carrierComplexity.toNat+D.blocks)) := by
  have hC1 : 1 ≤ C := by linarith
  have hCp : 0 < C := by linarith
  have hInv : C⁻¹ ≤ 1 := (inv_le_one₀ hCp).mpr hC1
  have h4B : C⁻¹ ≤ (4 : ℝ) ∧ 4 ≤ C := ⟨by linarith,hC⟩
  have hb := allocation_exponent_bounds D hg
  have h4 := rpow_le_nat_pow_of_bounds hC1 h4B hb.1
  have hs := rpow_le_nat_pow_of_bounds hC1 hS hb.2.1
  have hr := rpow_le_nat_pow_of_bounds hC1 hR hb.2.2
  have hY := (inverseY_branch x hx).1
  have hSpos : 0 < sourceAction x := by rw [sourceAction_eq_Z];exact Analysis.marked_Z_pos _ hY
  have hRpos : 0 < sourceRho x := r_pos _ hY
  rw [scalePower_product_quotient D.stableVertices D.genus D.degree D.g x hx]
  calc
    _ ≤ C^(D.carrierComplexity.toNat+D.blocks)*C^(D.carrierComplexity.toNat+D.blocks)*
        C^(D.carrierComplexity.toNat+D.blocks) := by
      gcongr
      all_goals first | exact (Real.rpow_pos_of_pos hRpos _).le | exact (Real.rpow_pos_of_pos hSpos _).le
    _ = _ := by
      rw [show 3*(D.carrierComplexity.toNat+D.blocks)=
        (D.carrierComplexity.toNat+D.blocks)+(D.carrierComplexity.toNat+D.blocks)+
          (D.carrierComplexity.toNat+D.blocks) by omega]
      simp only [pow_add]

end WP.V5.Stage1.SublinearEnvelope
