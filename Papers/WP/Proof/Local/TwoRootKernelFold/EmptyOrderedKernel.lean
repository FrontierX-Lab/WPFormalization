import Papers.WP.Proof.Local.TwoCarrierTypedOuter.Fubini
import Papers.WP.Proof.Local.TwoCarrierTypedWhole.Bounds
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.LiteralIdentification

/-! The empty-complement branch of the original ordered slot integration. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators

namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre
open WP.V5.GenuineChildCut WP.V5.SourceUnbox
open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairSource WP.V5.Stage1.PairFixedTypes
open WP.V5.Stage1.PairTypedSigned WP.V5.Stage1.PairTypedOuter WP.V5.Stage1.PairTypedEdges
open WP.V5.Stage1.PairTypedWhole WP.V5.Stage1.BoundaryGraph WP.Task2.CoefficientsWindows

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

/-- When there is no exterior piece, the actual ordered pair at fixed
root types has one possible genus/histogram record. The mass is zero
away from its exact original stability, connectivity and Euler tests. -/
theorem printed_signed_empty_density {k1 k2 : ℕ} (p : EmptyPatternIndex (k1+k2))
    (g n : ℕ) (tg ta : Fin 2 → ℕ)
    (x : PositiveLengths (Fintype.card (EmptyPair p.val)))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    let T := emptySkeleton p.val p.property (Equiv.refl _)
    (∑' t : EmptyInner n,
      printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inr ⟨p,t⟩) x) =
    if ta 0 + ta 1 = n ∧ (∀ i, WP.Stable (tg i) (T.degree i + ta i)) ∧
      T.Connected ∧ (tg 0 + tg 1) + Fintype.card (EmptyPair p.val) + 1 = g + 2 then
      ((∏ e, x.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) *
        ((n.factorial : ℝ) /
          ((cuspVolume G g n) * ((ta 0).factorial : ℝ)*((ta 1).factorial : ℝ))) *
        emptySignedKernel F p.val p.property (tg 0) (tg 1) (ta 0) (ta 1) x
          R S hR hS j k hj hk f q
    else 0 := by
  let y (t : EmptyInner n) :=
    printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inr ⟨p,t⟩) x
  let T := emptySkeleton p.val p.property (Equiv.refl _)
  have hSum (a : (Fin 2 →₀ ℕ)) (ha : a ∈ Finset.finsuppAntidiag Finset.univ n) :
      a 0 + a 1 = n := by
    simpa only [Fin.sum_univ_two] using (Finset.mem_finsuppAntidiag.mp ha).1
  have hTypeSum (t : EmptyInner n)
      (ht : EmptyTypes t.1 t.2.1 t.2.2.val tg ta) : ta 0 + ta 1 = n := by
    rw [← (ht 0).2, ← (ht 1).2]
    exact hSum t.2.2.val t.2.2.property
  have hZero (t : EmptyInner n)
      (ht : ¬ EmptyTypes t.1 t.2.1 t.2.2.val tg ta) : y t = 0 := by
    simp only [y, printedSignedTerm, ht, false_and, ite_false, zero_mul, mul_zero]
  dsimp only
  change (∑' t, y t) = _
  by_cases ha : ta 0 + ta 1 = n
  · let a : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ta
    have haFun (i : Fin 2) : a i = ta i := rfl
    have haMem : a ∈ Finset.finsuppAntidiag Finset.univ n := by
      apply Finset.mem_finsuppAntidiag.mpr
      exact ⟨by simpa only [Fin.sum_univ_two,haFun] using ha, Finset.subset_univ _⟩
    let t₀ : EmptyInner n := ⟨tg 0, tg 1, ⟨a,haMem⟩⟩
    have ht₀ : EmptyTypes (tg 0) (tg 1) a tg ta := by
      intro i
      constructor
      · fin_cases i <;> simp
      · exact haFun i
    have hunique (t : EmptyInner n)
        (ht : EmptyTypes t.1 t.2.1 t.2.2.val tg ta) : t = t₀ := by
      rcases t with ⟨u,v,b⟩
      have hu : u = tg 0 := by simpa only [ite_true] using (ht 0).1
      have hv : v = tg 1 := by simpa only [ite_false, show (1 : Fin 2) ≠ 0 by decide] using (ht 1).1
      have hb : b = ⟨a,haMem⟩ := Subtype.ext (Finsupp.ext fun i => (ht i).2.trans (haFun i).symm)
      subst u
      subst v
      subst b
      rfl
    rw [tsum_eq_single t₀ (fun t ht => hZero t (fun h => ht (hunique t h)))]
    have htfun (i : Fin 2) : (if i = 0 then tg 0 else tg 1) = tg i := by
      fin_cases i <;> simp
    have hx (e : Fin (Fintype.card (EmptyPair p.val))) :
        (ENNReal.ofReal (x.val e)).toReal = x.val e :=
      ENNReal.toReal_ofReal (x.property e).le
    by_cases hC : (∀ i, WP.Stable (tg i) (T.degree i+ta i)) ∧ T.Connected ∧
        (tg 0 + tg 1) + Fintype.card (EmptyPair p.val) + 1 = g + 2
    · have hC' : (∀ i, WP.Stable (tg i) ((emptySkeleton p.val p.property
          (Equiv.refl _)).degree i+ta i)) ∧
          (emptySkeleton p.val p.property (Equiv.refl _)).Connected ∧
          (tg 0 + tg 1) + Fintype.card (EmptyPair p.val) + 1 = g + 2 := hC
      simp only [y,t₀,printedSignedTerm,coefficient,edgeCount,ht₀,htfun,haFun,
        Fin.sum_univ_two,ha,hC',forall_const,true_and,ite_true,ENNReal.toReal_mul,ENNReal.toReal_div,
        ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_prod,hx]
      have hCusp : 0 ≤ cuspVolume G g n := ENNReal.toReal_nonneg
      rw [ENNReal.toReal_ofReal hCusp]
      ring
    · have hC' : ¬ ((∀ i, WP.Stable (tg i) ((emptySkeleton p.val p.property
          (Equiv.refl _)).degree i+ta i)) ∧
          (emptySkeleton p.val p.property (Equiv.refl _)).Connected ∧
          (tg 0 + tg 1) + Fintype.card (EmptyPair p.val) + 1 = g + 2) := hC
      simp only [y,t₀,printedSignedTerm,ht₀,htfun,haFun,Fin.sum_univ_two,
        ha,true_and,ite_true,ite_eq_right hC',zero_mul,mul_zero]
  · have hz (t : EmptyInner n) : y t = 0 :=
      hZero t (fun ht => ha (hTypeSum t ht))
    simp only [hz,tsum_zero,ha,false_and,ite_false]

/-- The exact no-exterior coefficient has the same parent normalization:
the numerator is one on its unique admissible empty exterior allocation. -/
theorem printed_signed_empty_coefficient_density {k1 k2 : ℕ} (p : EmptyPatternIndex (k1+k2))
    (g n : ℕ) (hn : 1 ≤ n) (hParent : WP.Stable g n) (tg ta : Fin 2 → ℕ)
    (x : PositiveLengths (Fintype.card (EmptyPair p.val)))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    let T := emptySkeleton p.val p.property (Equiv.refl _)
    let Q : ℝ := 2 * Real.pi ^ 2
    let r := Fintype.card (EmptyPair p.val)
    (∑' t : EmptyInner n,
      printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inr ⟨p,t⟩) x) =
    if ta 0 + ta 1 = n ∧ (∀ i, WP.Stable (tg i) (T.degree i + ta i)) ∧
      T.Connected ∧ (tg 0 + tg 1) + r + 1 = g + 2 then
      ((∏ e, x.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) *
        (((n : ℝ)*Q^(-(r : ℤ))) / (((ta 0).factorial : ℝ)*((ta 1).factorial : ℝ))) *
        (emptySignedKernel F p.val p.property (tg 0) (tg 1) (ta 0) (ta 1) x
            R S hR hS j k hj hk f q /
          (Q ^ WP.dimension (tg 0) (ta 0 + k1) * Q ^ WP.dimension (tg 1) (ta 1 + k2))) *
        (realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))⁻¹
    else 0 := by
  let T := emptySkeleton p.val p.property (Equiv.refl _)
  let Q : ℝ := 2 * Real.pi ^ 2
  let r := Fintype.card (EmptyPair p.val)
  dsimp only
  rw [printed_signed_empty_density F p g n tg ta x R S hR hS j k hj hk f q]
  split_ifs with ha
  · have haSum : ta 0 + ta 1 = n := ha.1
    have he : tg 0 + tg 1 + r + 1 = g + 2 := ha.2.2.2
    have h0 : WP.Stable (tg 0) (ta 0 + k1) := by
      simpa only [empty_first_degree, Nat.add_comm] using ha.2.1 (0 : Fin 2)
    have h1 : WP.Stable (tg 1) (ta 1 + k2) := by
      simpa only [empty_second_degree, Nat.add_comm] using ha.2.1 (1 : Fin 2)
    have hr : 2*r = k1+k2 := by
      have hc := Fintype.card_congr
        (emptyGermSlotEquiv p.val p.property (Equiv.refl (Fin r)))
      simp only [Fintype.card_prod, Fintype.card_fin] at hc
      omega
    have hDim : WP.dimension (tg 0) (ta 0+k1) + WP.dimension (tg 1) (ta 1+k2) + r =
        WP.dimension g n := by
      unfold WP.Stable at h0 h1 hParent
      unfold WP.dimension
      omega
    have hExp : Q ^ WP.dimension g n =
        (Q ^ WP.dimension (tg 0) (ta 0+k1) * Q ^ WP.dimension (tg 1) (ta 1+k2)) * Q^r := by
      rw [← hDim, pow_add, pow_add]
    have hQ : Q ≠ 0 := by unfold Q; positivity
    have hVol := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hParent hn
    have hnfac : (n.factorial : ℝ) = (n : ℝ)*((n-1).factorial : ℝ) := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hm, Nat.factorial_succ]
      simp only [Nat.succ_sub_one, Nat.cast_mul]
    change _ = _ * (((n : ℝ)*Q^(-(r : ℤ))) / _) *
      (_ / (Q ^ WP.dimension (tg 0) (ta 0+k1) * Q ^ WP.dimension (tg 1) (ta 1+k2))) *
        (realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))⁻¹
    rw [parent_coefficient_geometric P G g n hn hParent, hnfac, zpow_neg, zpow_natCast]
    change _ = _ * _ * _ * (cuspVolume G g n /
      (Q ^ WP.dimension g n * ((n-1).factorial : ℝ)))⁻¹
    rw [hExp]
    field_simp [hQ,hVol.ne',pow_ne_zero]
  · rfl

end WP.V5.Stage1.PairKernelFold
