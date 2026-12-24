import Papers.WP.Proof.Coefficients.ClassifiedWeight.EndpointPower

/-! The original no-carrier labelled WP graph weight for simple cuts, (U.3). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
open Set Filter Real
open scoped Topology BigOperators
universe u v

namespace WP.V5.Stage1.ClassifiedWeight
open WP WP.External WP.RandomGeometry WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.GraphLabels WP.V5.Stage1.CarrierBox

private def noCarrier : Fin 0 → ℕ := Fin.elim0
private def noCarrierLengths : ∀ i, Fin (noCarrier i) → ℝ := fun i => Fin.elim0 i

/-- Sum of all original WP volume terms and exact cusp multinomials for the
classified graph of q labelled simple cuts, with no distinguished carrier. -/
def actualSimpleClassifiedLabeledWeight (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (q u₀ v₀ w : ℕ) (p : Fin w → ℕ) (g n : ℕ)
    (Lc : ∀ i, Fin (capDegrees u₀ v₀ i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) : ℝ :=
  labeledGraphGenusSum P G g n
    (joinedAllocations (u₀+v₀) w (g-fixedGraphGenusDeficit 0 (2*q) 0 (u₀+v₀+w) q) p)
    (joinedDegrees (capDegrees u₀ v₀) p) (joinedLengths (capDegrees u₀ v₀) p Lc Ls)
    noCarrier noCarrier noCarrier noCarrierLengths

/-- Exact normalization of a volume term when the cut has no distinguished carrier. -/
theorem simple_labeled_term_normalization (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (g n q : ℕ) (a p m : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (hn : 1 ≤ n) (hParent : Stable g n) (hOutside : ∀ i, Stable (a i) (p i+m i))
    (hEuler : (∑ i, (a i:ℤ))+q+1=(g:ℤ)+b)
    (hSlots : ∑ i, (p i:ℤ)=2*(q:ℤ)) (hCusps : ∑ i, (m i:ℤ)=(n:ℤ)) :
    labeledGraphTerm P G g n a p m L noCarrier noCarrier noCarrier noCarrierLengths =
      ((n:ℝ)*(2*Real.pi^2)^(-(q:ℤ))) *
        ((∏ i, boundaryCoefficient P G (a i) (p i) (L i) (m i)) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  let Q : ℝ := 2*Real.pi^2
  let V : ℝ := exteriorVolumeProduct P G a p m L
  let po : ℝ := ∏ i, Q^(dimension (a i) (p i+m i))
  let pp : ℝ := Q^(dimension g n)
  have hQ : Q ≠ 0 := by dsimp only [Q];positivity
  have hpo : po ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ hQ)
  have hpp : pp ≠ 0 := pow_ne_zero _ hQ
  have hmf : (∏ i, ((m i).factorial:ℝ)) ≠ 0 := by positivity
  have hnf : ((n-1).factorial:ℝ) ≠ 0 := by positivity
  have hcv := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hParent hn
  have hDim : (∑ i, (dimension (a i) (p i+m i):ℤ))-(dimension g n:ℤ)=-(q:ℤ) := by
    rw [dimension_sum_int _ _ _ hOutside,dimension_int _ _ hParent]
    omega
  have hPow := component_power_balance Q hQ (fun i => dimension (a i) (p i+m i))
    (fun i : Fin 0 => Fin.elim0 i) (dimension g n) (-(q:ℤ))
    (by simpa only [Fin.sum_univ_zero,add_zero] using hDim)
  have hpow : po=pp*Q^(-(q:ℤ)) := by simpa only [po,pp,Fin.prod_univ_zero,mul_one] using hPow
  have hfac : (n.factorial:ℝ) = (n:ℝ)*((n-1).factorial:ℝ) := by
    have he : n=n-1+1 := by omega
    conv_lhs => rw [he,Nat.factorial_succ,Nat.cast_mul,←he]
  rw [labeledGraphTerm,exterior_coefficient_product_exact P G a p m L hOutside,
    parent_coefficient_geometric P G g n hn hParent]
  simp only [carrierVolumeProduct,Fin.prod_univ_zero,one_mul,hfac]
  change _ = ((n:ℝ)*Q^(-(q:ℤ))) *
    ((V/(po*(∏ i,((m i).factorial:ℝ))))/(cuspVolume G g n/(pp*((n-1).factorial:ℝ))))
  field_simp [hmf,hnf,hcv.ne',hpo,hpp]
  linear_combination V*hpow

private theorem simple_labeled_genus_sum_coefficient (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (g n q : ℕ) (A : Finset (Fin b → ℕ)) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (hn : 1 ≤ n) (hParent : Stable g n)
    (hEuler : ∀ a ∈ A, (∑ i, (a i:ℤ))+q+1=(g:ℤ)+b) (hSlots : ∑ i, (p i:ℤ)=2*(q:ℤ)) :
    labeledGraphGenusSum P G g n A p L noCarrier noCarrier noCarrier noCarrierLengths =
      ((n:ℝ)*(2*Real.pi^2)^(-(q:ℤ))) *
        (PowerSeries.coeff n (allocatedBoundarySeries P G p L A) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  classical
  rw [labeledGraphGenusSum,allocatedBoundarySeries,map_sum,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [labeledGraphAllocation,PowerSeries.coeff_prod,Finset.sum_div,Finset.mul_sum]
  simp only [Fin.sum_univ_zero,Nat.sub_zero]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [boundarySeries,PowerSeries.coeff_mk]
  by_cases hs : ∀ i, Stable (a i) (p i+m i)
  · have hCusps : ∑ i : Fin b, (m i:ℤ) = (n:ℤ) := by
      exact_mod_cast (Finset.mem_finsuppAntidiag.mp hm).1
    rw [ite_eq_left hs]
    exact simple_labeled_term_normalization P G g n q a p m L hn hParent hs (hEuler a ha) hSlots hCusps
  · rw [ite_eq_right hs,boundary_coefficient_product_unstable P G a p m L hs,zero_div,mul_zero]

/-- Exact P^{-q} normalization of the finite labelled graph of simple cuts. -/
theorem actual_simple_classified_weight_coefficient (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (q u₀ v₀ w g n : ℕ) (p : Fin w → ℕ)
    (hSlots : (∑ i,p i)+u₀+2*v₀=2*q) (hConnected : u₀+v₀+w≤q+1)
    (hg : fixedGraphGenusDeficit 0 (2*q) 0 (u₀+v₀+w) q ≤ g)
    (hn : 1 ≤ n) (hParent : Stable g n)
    (Lc : ∀ i, Fin (capDegrees u₀ v₀ i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) :
    actualSimpleClassifiedLabeledWeight P G q u₀ v₀ w p g n Lc Ls =
      ((n:ℝ)*(2*Real.pi^2)^(-(q:ℤ))) *
        (PowerSeries.coeff n (classifiedGraphSeries P G (u₀+v₀) w
          (g-fixedGraphGenusDeficit 0 (2*q) 0 (u₀+v₀+w) q) (capDegrees u₀ v₀) p Lc Ls) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  let d := fixedGraphGenusDeficit 0 (2*q) 0 (u₀+v₀+w) q
  let A := joinedAllocations (u₀+v₀) w (g-d) p
  have hConn : u₀+v₀+w+q ≤ 2*q-0+1 := by omega
  have hD := connected_genus_deficit_eq 0 (2*q) 0 (u₀+v₀+w) q (by omega) hConn
  have hEuler : ∀ a ∈ A, (∑ i,(a i:ℤ))+q+1=(g:ℤ)+(u₀+v₀+w:ℕ) := by
    intro a ha
    have hA := joinedAllocations_genus_sum (u₀+v₀) w (g-d) p a ha
    have hGen : (∑ i,(a i:ℤ))=((g-d:ℕ):ℤ) := by exact_mod_cast hA
    have hD' : d + (u₀+v₀+w)+q = 2*q+1 := by simpa only [zero_add,add_zero] using hD
    have hN : ((g-d:ℕ):ℤ)+(d:ℤ)=(g:ℤ) := by exact_mod_cast Nat.sub_add_cancel hg
    omega
  have hs : ∑ i, ((joinedDegrees (capDegrees u₀ v₀) p i):ℤ)=2*(q:ℤ) := by
    have he := classified_source_slots (2*q) 0 u₀ v₀ w p (by simpa using hSlots)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,mul_zero,sub_zero] using he
  unfold actualSimpleClassifiedLabeledWeight
  rw [simple_labeled_genus_sum_coefficient P G g n q A _ _ hn hParent hEuler hs,joined_series_identification]

/-- U.3 for the actual labelled simple-edge graph volume. The constant
is uniform over the full length box and precedes every cusp-dominated
sequence. The coefficient profile depends only on the real exterior
components and their Euler/slot relations. -/
theorem actual_simple_classified_weight_cusp_endpoint_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (q u₀ v₀ w : ℕ) (hq : q=1 ∨ q=2) (p : Fin w → ℕ) (hp : ∀ i, 1 ≤ p i)
    (hSlots : (∑ i,p i)+u₀+2*v₀=2*q) (hConnected : u₀+v₀+w≤q+1) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    let R : ℝ := (q:ℝ)-1-u₀+w
    let B : ℝ := (3*(q:ℝ)-3*u₀-v₀)/2
    ∃ C : ℝ, 0 < C ∧ ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun j => (ns j:ℝ)/(gs j:ℝ)) atTop atTop → ∀ᶠ j in atTop,
      ∀ (Lc : ∀ i, Fin (capDegrees u₀ v₀ i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
        (∀ i t, Lc i t ∈ Icc (0:ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0:ℝ) L₀) →
        let F := actualSimpleClassifiedLabeledWeight P G q u₀ v₀ w p (gs j) (ns j) Lc Ls
        0 ≤ F ∧ F/(ns j:ℝ)^q ≤ C*(gs j:ℝ)^(-R)*(1-primitiveSaddleX (gs j) (ns j)/xCritical)^B := by
  dsimp only
  have hConn : u₀+v₀+w+q ≤ 2*q-0+1 := by omega
  obtain ⟨C,M,hC,hM,hprofile⟩ := classified_coefficient_fixed_profile P G 0 (2*q) 0 u₀ v₀ w q p hq hp
    (by simpa only [mul_zero,add_zero] using hSlots) hConn L₀ hL₀
  obtain ⟨K,hK,hbound⟩ := pattern_scale_cusp_endpoint_bound 0 (2*q) 0 u₀ v₀ w q 0
  let Q : ℝ := (2*Real.pi^2)^(-(q:ℤ))
  have hQ : 0 < Q := zpow_pos (by positivity) _
  refine ⟨Q*C*K,mul_pos (mul_pos hQ hC) hK,?_⟩
  intro gs ns hg hd
  filter_upwards [hbound gs ns hg hd,cusp_endpoint_profile_sizes gs ns hg hd M hM,
    hg.eventually_ge_atTop (graphGenusThreshold 0 (2*q) 0 u₀ v₀ w q)] with j hj hsize hgj
  intro Lc Ls hLc hLs
  let d := fixedGraphGenusDeficit 0 (2*q) 0 (u₀+v₀+w) q
  let x := primitiveSaddleX (gs j) (ns j)
  have hgt : 2*d+(u₀+v₀+w)+16 ≤ gs j := (le_max_left _ _).trans hgj
  have hdg : d ≤ gs j := by omega
  have hn : 1 ≤ ns j := by have := hsize.1; omega
  have hPar : Stable (gs j) (ns j) := by unfold Stable; omega
  have h := hprofile (gs j) (ns j) 0 hgj (Nat.zero_le _) hsize.2 Lc Ls hLc hLs
  let Γ := classifiedGraphSeries P G (u₀+v₀) w (gs j-d) (capDegrees u₀ v₀) p Lc Ls
  have hΓ : 0 ≤ PowerSeries.coeff (ns j) Γ := by
    dsimp only [Γ]
    rw [← joined_series_identification]
    exact actual_allocated_coefficient_nonneg P G _ _ _ _
  have hparent : 0 < realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j-1) := by
    rw [parent_coefficient_geometric P G (gs j) (ns j) hn hPar]
    exact div_pos (WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G (gs j) (ns j) hPar hn) (by positivity)
  rw [actual_simple_classified_weight_coefficient P G q u₀ v₀ w (gs j) (ns j) p hSlots hConnected hdg hn hPar Lc Ls]
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hQ.le) (div_nonneg hΓ hparent.le),?_⟩
  have hR : (2*(0:ℝ)+((2*q:ℕ):ℝ)-u₀+w-q-1)=q-1-u₀+w := by push_cast;ring
  have hB : (5*(0:ℝ)+3*(((2*q:ℕ):ℝ)-u₀-q)-0-v₀)/2=(3*(q:ℝ)-3*u₀-v₀)/2 := by push_cast;ring
  have hup : PowerSeries.coeff (ns j) Γ / realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j-1) ≤
      C*x^((0:ℤ)-1)*patternScale 0 (2*q) 0 u₀ v₀ w q (gs j) x := by
    simpa only [Nat.sub_zero,Nat.cast_zero] using h.2
  calc
    _ ≤ ((ns j:ℝ)*Q*(C*x^((0:ℤ)-1)*patternScale 0 (2*q) 0 u₀ v₀ w q (gs j) x))/(ns j:ℝ)^q :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hup (mul_nonneg (Nat.cast_nonneg _) hQ.le))
        (pow_nonneg (Nat.cast_nonneg _) _)
    _ = (Q*C)*((ns j:ℝ)*x^((0:ℤ)-1)*patternScale 0 (2*q) 0 u₀ v₀ w q (gs j) x/(ns j:ℝ)^q) := by ring
    _ ≤ _ := by
      simp only [Nat.cast_zero] at hj
      rw [hR,hB] at hj
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hj (mul_nonneg hQ.le hC.le)

/-- The simple-edge powers and the leading-case classification in U.1. -/
theorem cusp_simple_endpoint_exponent_guards (q u₀ v₀ w : ℕ) (hw : 1 ≤ w)
    (hConnected : u₀+v₀+w≤q+1) :
    let R : ℝ := (q:ℝ)-1-u₀+w
    let B : ℝ := (3*(q:ℝ)-3*u₀-v₀)/2
    (v₀:ℝ)+2*w-2 ≤ R ∧ 0 ≤ R ∧ (v₀:ℝ)+3*((w:ℝ)-1)/2 ≤ B ∧ 0 ≤ B ∧
    (R=0 ↔ v₀=0 ∧ w=1 ∧ u₀=q) := by
  dsimp only
  have hcon : (u₀:ℝ)+v₀+w≤q+1 := by exact_mod_cast hConnected
  have hwR : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hvR : (0:ℝ) ≤ v₀ := Nat.cast_nonneg _
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  constructor
  · intro h
    have hZ : (q:ℤ)-1-u₀+w=0 := by exact_mod_cast h
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    push_cast
    ring

end WP.V5.Stage1.ClassifiedWeight
