import Papers.WP.Proof.Local.TwoRootFiniteAttachmentAggregate.Aggregate

/-! Keep the actual carrier budgets in the positive-density model. The
complete leading two-root expression factorizes before removing either guard. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v w

namespace WP.V5.Stage1.PairFiniteAttachment
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceLeading

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc}

/-- The original single-carrier attachment with its actual complexity cap. -/
def eligibleAttachmentMass (F : FibreFamily G) (M a d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
    (lam W : ℝ) : ℝ≥0∞ :=
  if a+d ≤ M+2 then stableAttachmentMass F a d R hR j hj f lam W else 0

private theorem planar_index_term_guard (F : FibreFamily G) (M : ℕ)
    {k1 k2 : ℕ} (p : SlotPattern (k1+k2)) (a0 a1 : Fin (M+3))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) (lam W : ℝ) :
    indexTerm F M p ((fun _ => 0),![a0,a1]) R S hR hS j k hj hk f q lam W =
      if h : (WP.Stable 0 (a0.val+k1) ∧ a0.val+k1 ≤ M+2) ∧
          (WP.Stable 0 (a1.val+k2) ∧ a1.val+k2 ≤ M+2) then
        planarIntegral F p a0.val a1.val h.1.1 h.2.1 R S hR hS j k hj hk f q lam W else 0 := by
  let h := rootLabels p 0 0
  let d := rootLabels p (![a0,a1] 0).val (![a0,a1] 1).val
  have hh : h = fun _ => 0 := rootLabels_zeros p
  have hd0 : d (selectedRoots p 0) = a0.val := by
    simpa only [d,Matrix.cons_val_zero,Matrix.cons_val_one] using rootLabels_zero p a0.val a1.val
  have hd1 : d (selectedRoots p 1) = a1.val := by
    simpa only [d,Matrix.cons_val_zero,Matrix.cons_val_one] using rootLabels_one p a0.val a1.val
  let actual := WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
    WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
    2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1 ≤ M+2 ∧
    2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2 ≤ M+2
  have hIff : actual ↔
      (WP.Stable 0 (a0.val+k1) ∧ a0.val+k1 ≤ M+2) ∧
        (WP.Stable 0 (a1.val+k2) ∧ a1.val+k2 ≤ M+2) := by
    unfold actual
    rw [hh,hd0,hd1]
    simp only [mul_zero,zero_add]
    tauto
  change (if ht : actual then modelIntegral F p h d ht.1 ht.2.1 R S hR hS j k hj hk f q lam W else 0) = _
  by_cases hb : (WP.Stable 0 (a0.val+k1) ∧ a0.val+k1 ≤ M+2) ∧
      (WP.Stable 0 (a1.val+k2) ∧ a1.val+k2 ≤ M+2)
  · rw [dite_eq_left (hIff.mpr hb),dite_eq_left hb]
    have he := modelIntegral_eq_sampled F p h d a0.val a1.val hh hd0 hd1 (hIff.mpr hb).1
      (hIff.mpr hb).2.1 R S hR hS j k hj hk f q lam W
    simpa only [sampledPlanarIntegral,planarIntegral,d,Matrix.cons_val_zero,Matrix.cons_val_one] using he
  · rw [dite_eq_right (fun ha => hb (hIff.mp ha)),dite_eq_right hb]

variable (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0) (F : FibreFamily G)
  (hF : ∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho)) =
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF in
/-- At every inherited cusp count, the original genus-zero summand keeps
both independent physical budgets and has exactly the two attachment masses. -/
theorem fixed_cusp_pattern_sum_eq_eligible_product (M k1 k2 : ℕ) (a0 a1 : Fin (M+3))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) (lam : ℝ) (hlam : 0 < lam) (W : ℝ) :
    ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹ *
      (∑ p : SlotPattern (k1+k2), if (twoRootSkeleton p (Equiv.refl _)).Connected then
        indexTerm F M p ((fun _ => 0),![a0,a1]) R S hR hS j k hj hk f q lam W else 0) =
      eligibleAttachmentMass F M a0.val k1 R hR j hj f lam W *
        eligibleAttachmentMass F M a1.val k2 S hS k hk q lam W := by
  by_cases h0 : WP.Stable 0 (a0.val+k1) ∧ a0.val+k1 ≤ M+2
  · by_cases h1 : WP.Stable 0 (a1.val+k2) ∧ a1.val+k2 ≤ M+2
    · let J (p : SlotPattern (k1+k2)) :=
        planarIntegral F p a0.val a1.val h0.1 h1.1 R S hR hS j k hj hk f q lam W
      have hTerm (p : SlotPattern (k1+k2)) :
          indexTerm F M p ((fun _ => 0),![a0,a1]) R S hR hS j k hj hk f q lam W = J p := by
        rw [planar_index_term_guard F M p a0 a1 R S hR hS j k hj hk f q lam W, dite_eq_left ⟨h0,h1⟩]
      have hSum :
          (∑ p : SlotPattern (k1+k2), if (twoRootSkeleton p (Equiv.refl _)).Connected then J p else 0) =
            ∑ p : {p : SlotPattern (k1+k2) // (twoRootSkeleton p (Equiv.refl _)).Connected}, J p.val := by
        rw [←Finset.sum_filter]
        exact Finset.sum_subtype _ (fun p => by simp) _
      simp_rw [hTerm]
      rw [hSum]
      simpa only [eligibleAttachmentMass,ite_eq_left h0.2,ite_eq_left h1.2,stableAttachmentMass,
        dite_eq_left h0.1,dite_eq_left h1.1,attachmentMass,J,planarIntegral] using
        actual_planar_model_integrals_eq_product W0 S0 F hF
          (fun p => rootLabels p.val a0.val a1.val) a0.val a1.val
          (fun p => rootLabels_zero p.val _ _) (fun p => rootLabels_one p.val _ _)
          h0.1 h1.1 lam hlam W R S hR hS j k hj hk f q
    · have hTerm (p : SlotPattern (k1+k2)) :
          indexTerm F M p ((fun _ => 0),![a0,a1]) R S hR hS j k hj hk f q lam W = 0 := by
        rw [planar_index_term_guard F M p a0 a1 R S hR hS j k hj hk f q lam W,
          dite_eq_right (fun h => h1 h.2)]
      simp_rw [hTerm,ite_self,Finset.sum_const_zero,mul_zero]
      by_cases h : a1.val+k2 ≤ M+2
      · have hn : ¬ WP.Stable 0 (a1.val+k2) := fun hs => h1 ⟨hs,h⟩
        simp [eligibleAttachmentMass,h,stableAttachmentMass,hn]
      · simp [eligibleAttachmentMass,h]
  · have hTerm (p : SlotPattern (k1+k2)) :
        indexTerm F M p ((fun _ => 0),![a0,a1]) R S hR hS j k hj hk f q lam W = 0 := by
      rw [planar_index_term_guard F M p a0 a1 R S hR hS j k hj hk f q lam W,
        dite_eq_right (fun h => h0 h.1)]
    simp_rw [hTerm,ite_self,Finset.sum_const_zero,mul_zero]
    by_cases h : a0.val+k1 ≤ M+2
    · have hn : ¬ WP.Stable 0 (a0.val+k1) := fun hs => h0 ⟨hs,h⟩
      simp [eligibleAttachmentMass,h,stableAttachmentMass,hn]
    · simp [eligibleAttachmentMass,h]

include hF in
/-- The complete frozen leading expression factorizes with both original
caps and the separate physical length integrals unchanged. -/
theorem finiteModelValue_eq_eligible_attachment_product (M : ℕ)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) (lam : ℝ) (hlam : 0 < lam) (W : ℝ) :
    finiteModelValue F M R S hR hS j k hj hk f q lam W =
      (∑ d ∈ Finset.range (M+3),∑ a ∈ Finset.range (M+3),
        eligibleAttachmentMass F M a d R hR j hj f lam W) *
      (∑ d ∈ Finset.range (M+3),∑ a ∈ Finset.range (M+3),
        eligibleAttachmentMass F M a d S hS k hk q lam W) := by
  have hPair (k1 k2 : ℕ) :
      ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹ *
        (∑ p : SlotPattern (k1+k2), if (twoRootSkeleton p (Equiv.refl _)).Connected then
          ∑ t, indexTerm F M p t R S hR hS j k hj hk f q lam W else 0) =
      ∑ a0 : Fin (M+3), ∑ a1 : Fin (M+3),
          eligibleAttachmentMass F M a0.val k1 R hR j hj f lam W *
            eligibleAttachmentMass F M a1.val k2 S hS k hk q lam W := by
    have hRewrite :
        (∑ p : SlotPattern (k1+k2), if (twoRootSkeleton p (Equiv.refl _)).Connected then
          ∑ t, indexTerm F M p t R S hR hS j k hj hk f q lam W else 0) =
        ∑ a0 : Fin (M+3),∑ a1 : Fin (M+3),∑ p : SlotPattern (k1+k2),
          if (twoRootSkeleton p (Equiv.refl _)).Connected then
            indexTerm F M p ((fun _ => 0),![a0,a1]) R S hR hS j k hj hk f q lam W else 0 := by
      simp_rw [index_sum_eq_planar,sum_two_coordinates]
      exact sum_guard_two_coordinates _ _
    rw [hRewrite,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a0 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a1 _
    exact fixed_cusp_pattern_sum_eq_eligible_product W0 S0 F hF M k1 k2 a0 a1
      R S hR hS j k hj hk f q lam hlam W
  unfold finiteModelValue
  simp_rw [hPair]
  exact two_finite_attachment_sums (M+3)
    (fun d a => eligibleAttachmentMass F M a d R hR j hj f lam W)
    (fun d a => eligibleAttachmentMass F M a d S hS k hk q lam W)

end WP.V5.Stage1.PairFiniteAttachment
