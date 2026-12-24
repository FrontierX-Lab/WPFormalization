import Papers.WP.Proof.Combinatorics.ProfileAggregate.MixedEdgeBudget

/-! Apply the established profile coefficient estimate to the actual exterior
arrays after the two marked-edge half-sides have been included in the budget.
Only the scalar coefficient parameters change. The original cut, original
root volumes and marked waist length are retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

open scoped BigOperators Classical
universe u v

namespace WP.V5.Stage1.ProfileAggregate
open Set WP.External WP.RandomGeometry WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.CarrierCut WP.V5.Stage1.ProfilePower WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.ProfileCover
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.ClassifiedWeight
open WP.V5.Stage1.BoundaryGraph

/-- The actual original one-carrier profile with one marked exterior waist
has linear total WP volume on every nonleading profile, uniformly over the
full physical edge box. The marked waist uses the original single edge. -/
theorem mixed_nonleading_profile_kernel_linear_bound
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) {r q : ℕ}
    (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.card = 1) (e : Fin r)
    (hOutside : S.edgeVertex (e,0) ∉ U ∧ S.edgeVertex (e,1) ∉ U)
    (hCover : ∀ f : Fin r, f ≠ e → S.edgeVertex (f,0) ∈ U ∨ S.edgeVertex (f,1) ∈ U)
    (h d : Fin q → ℕ) (hRoot : ∀ i ∈ U, Stable (h i) (S.degree i+d i))
    (p : ProfileIndex (Finset.univ \ U).card) (hp : ProfileIndex.Valid S U p) (hw : 1 ≤ p.stable)
    (hNonleading : ¬ ((∑ i ∈ U,h i) = 0 ∧ p.two = 0 ∧ p.stable = 1 ∧
      (S.emptyCuspData.internalEdges U).card = 0 ∧ carrierSlots S.emptyCuspData U = p.one))
    (L a b N : ℝ) (hL : 0 ≤ L) (ha : 0 < a) (hb : b < xCritical) (hN : 0 < N) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ g n : ℕ,
      graphGenusThreshold (∑ i ∈ U,h i) (carrierSlots S.emptyCuspData U+2)
        (S.emptyCuspData.internalEdges U).card p.one p.two p.stable 2 ≤ g →
      (∑ i ∈ U,d i) ≤ n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → (n : ℝ) ≤ N*(g : ℝ) →
      primitiveSaddleX g n ∈ Icc a b →
      ∀ x : Fin r → ℝ, (∀ f, x f ∈ Icc (0 : ℝ) L) →
        profileKernel P G S U h d g n
          (actualProfileAllocations S U p.order (g-genusDeficit r q U h)) x /
            cuspVolume G g n ≤ C*(g : ℝ) := by
  let H := ∑ i ∈ U,h i
  let k := carrierSlots S.emptyCuspData U+2
  let σ := (S.emptyCuspData.internalEdges U).card
  let D := ∑ i ∈ U,d i
  have hRank := carrierSlots_add_one_eq_rank_add_internal S.emptyCuspData U e hOutside hCover
  have hCard := source_component_count U p.order
  have hConn := connected_components_le S.emptyCuspData hS
  change q ≤ r+1 at hConn
  have hConnected : p.one+p.two+p.stable+2 ≤ k-σ+1 := by
    dsimp only [k,σ]
    omega
  have hDeficit : genusDeficit r q U h =
      fixedGraphGenusDeficit H k σ (p.one+p.two+p.stable) 2 := by
    unfold genusDeficit fixedGraphGenusDeficit
    dsimp only [H,k,σ]
    omega
  have hSlots : (∑ i, stableDegreesOf S U p.order i)+p.one+2*p.two+2*σ = k :=
    mixed_outside_degree_budget S U p.order hp e hOutside hCover
  have hU' : U.Nonempty := Finset.card_pos.mp (by omega)
  have hPos : ∀ i, 1 ≤ stableDegreesOf S U p.order i := fun i =>
    WP.V5.Stage1.RootedTransfer.outsideDegrees_positive S hS U hU' _
  obtain ⟨B,M,hB,hM,hCoeff⟩ := coefficient_profile_cap_degrees P G H k σ p.one p.two p.stable 2
    (capDegreesOf S U p.order) (stableDegreesOf S U p.order) hp (Or.inr rfl)
    hPos hSlots hConnected L hL
  obtain ⟨E,hE,hFactor⟩ := sourceParameterFactor_box_bound H k σ p.one p.two 2 D a b ha hb
  let R := rootBoxConstant P G S U h d L+1
  let Q : ℝ := (2*Real.pi^2)^(-(r : ℤ))/(∏ i ∈ U, ((d i).factorial : ℝ))
  have hR : 0 < R := by dsimp only [R]; linarith [rootBoxConstant_nonneg P G S U h d L]
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨N*Q*R*B*E,M,by positivity,hM,?_⟩
  intro g n hg hnRoot hSize hDens hx x hxL
  let xs := primitiveSaddleX g n
  have hCoef := hCoeff g n D hg hnRoot hSize
    (capLengthsOf S U p.order x) (stableLengthsOf S U p.order x)
    (fun _ _ => hxL _) (fun _ _ => hxL _)
  have hBox := actual_rootVolumeProduct_box P G S U h d hRoot L hL x hxL
  have hVol : rootVolumeProduct P G S U h d x ≤ R := hBox.2.trans (by dsimp only [R]; linarith)
  have hgT : 2*genusDeficit r q U h+(p.one+p.two+p.stable)+16 ≤ g := by
    rw [hDeficit]
    exact (le_max_left _ _).trans hg
  have hg1 : 1 ≤ g := by omega
  have hgn : genusDeficit r q U h ≤ g := by omega
  have hnR : 0 < ((n-1 : ℕ) : ℝ) := hM.trans_le (hSize.trans (min_le_right _ _))
  have hnNat : 0 < n-1 := by exact_mod_cast hnR
  have hn1 : 1 ≤ n := by omega
  have hParent : Stable g n := by unfold Stable; omega
  let ratio : ℝ := PowerSeries.coeff (n-D)
    (classifiedGraphSeries P G (p.one+p.two) p.stable (g-genusDeficit r q U h)
      (capDegreesOf S U p.order) (stableDegreesOf S U p.order)
      (capLengthsOf S U p.order x) (stableLengthsOf S U p.order x)) /
    realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)
  have hRatio : 0 ≤ ratio := by
    apply div_nonneg
    · rw [← actual_classified_series S U p.order P G]
      exact WP.V5.Stage1.CarrierBox.actual_allocated_coefficient_nonneg P G _ _ _ _
    · rw [parent_coefficient_geometric P G g n hn1 hParent]
      exact div_nonneg ENNReal.toReal_nonneg (by positivity)
  let ex : ℤ := 2*(2 : ℤ)-2*(H : ℤ)-(k : ℤ)+(p.one : ℤ)-(p.stable : ℤ)
  have hPow : 0 ≤ (g : ℝ)^ex := zpow_nonneg (Nat.cast_nonneg _) _
  have hScale : xs^((D : ℤ)-1)*patternScale H k σ p.one p.two p.stable 2 g xs =
      sourceParameterFactor H k σ p.one p.two 2 D xs * (g : ℝ)^ex := by
    simp only [patternScale,sourceParameterFactor,ex,Nat.cast_ofNat]
    ring
  have hCoef' : ratio ≤ B*sourceParameterFactor H k σ p.one p.two 2 D xs*(g : ℝ)^ex := by
    have ht := hCoef.2
    change _ ≤ B*xs^((D : ℤ)-1)*patternScale H k σ p.one p.two p.stable 2 g xs at ht
    rw [← hDeficit,mul_assoc,hScale,← mul_assoc] at ht
    exact ht
  have hFactor' := (le_abs_self _).trans (hFactor _ hx)
  have hEq := actual_classified_profile_parent_ratio S U p.order P G hS h d g n
    hn1 hParent hRoot hnRoot x (fun i => (hxL i).1)
  have hQEq : (n : ℝ)*(2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)) = (n : ℝ)*Q := by
    dsimp only [Q]
    ring
  rw [ite_eq_left hgn,hQEq] at hEq
  rw [hEq]
  have hReal : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hExp : 1+ex ≤ 1 := by
    have h' := mixed_nonleading_source_exponent_le_one S hS U hU h p e hOutside hCover hw hNonleading
    unfold sourceExponent at h'
    rw [hU,Nat.cast_one] at h'
    dsimp only [ex,H,k]
    rw [Nat.cast_add, Nat.cast_ofNat]
    omega
  have hPower : (g : ℝ)*(g : ℝ)^ex ≤ (g : ℝ) := by
    calc
      _ = (g : ℝ)^(1+ex) := by rw [zpow_add₀ hReal.ne',zpow_one]
      _ ≤ (g : ℝ)^(1 : ℤ) := zpow_le_zpow_right₀ (by exact_mod_cast hg1) hExp
      _ = _ := zpow_one _
  calc
    _ ≤ (n : ℝ)*Q*R*ratio :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hVol (mul_nonneg (Nat.cast_nonneg _) hQ.le)) hRatio
    _ ≤ (n : ℝ)*Q*R*(B*sourceParameterFactor H k σ p.one p.two 2 D xs*(g : ℝ)^ex) :=
      mul_le_mul_of_nonneg_left hCoef' (by positivity)
    _ ≤ (n : ℝ)*Q*R*(B*E*(g : ℝ)^ex) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFactor' hB.le) hPow) (by positivity)
    _ ≤ (N*(g : ℝ))*Q*R*(B*E*(g : ℝ)^ex) := by gcongr
    _ = (N*Q*R*B*E)*((g : ℝ)*(g : ℝ)^ex) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPower (by positivity)

end WP.V5.Stage1.ProfileAggregate
