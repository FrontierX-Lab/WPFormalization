import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EvaluationSeries
import Papers.WP.Proof.Coefficients.ClassifiedWeight.EndpointSimple
import Papers.WP.Proof.Analysis.ComplexFiniteExpGevreyTwo

/-! Exact coefficient of the ordered zero-boundary WP numerator in (R.5). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
open Filter Set
open scoped Topology BigOperators Classical
universe u v

namespace WP.V5.DenseGeometry
open WP WP.External WP.Analysis WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphLabels
open WP.V5.Stage1.ClassifiedWeight WP.RandomGeometry

variable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)

private lemma zero_boundary_coef_eq (g p j : ℕ) (hp : 1 ≤ p) :
    boundaryCoefficient P G g p (fun _ => 0) j = realCoeff (iteratedDeriv p (Phi P g)) j := by
  have h := boundary_coefficient_sandwich P G g p hp (fun _ => 0) (fun _ => le_rfl) j
  have hbudget : boundaryBudget (fun _ : Fin p => (0:ℝ))=1 := by simp [boundaryBudget]
  rw [hbudget,one_mul] at h
  exact le_antisymm h.2.2 h.2.1

private lemma marked_zero_boundary_taylor (g p : ℕ) (hp : 1 ≤ p) :
    taylor (iteratedDeriv p (Phi P g)) = PowerSeries.map Complex.ofRealHom (boundarySeries P G g p fun _ => 0) := by
  rw [taylor_real_lift (fun j => (EvaluationBridge.marked_coefficients P g p hp j).2)]
  congr 1
  ext j
  simpa only [boundarySeries,PowerSeries.coeff_mk] using (zero_boundary_coef_eq P G g p j hp).symm

private def rootTruncatedBoundarySeries (h r : ℕ) (θ : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun j => if j ≤ ⌊θ*(complexity h r:ℝ)⌋₊ then boundaryCoefficient P G h r (fun _ => 0) j else 0

private lemma root_truncated_taylor (h r : ℕ) (hr : 1 ≤ r) (θ : ℝ) :
    taylor (fun z => ∑ a ∈ Finset.range (⌊θ*(complexity h r:ℝ)⌋₊+1),
      WP.coeff (iteratedDeriv r (Phi P h)) a * z^a) =
      PowerSeries.map Complex.ofRealHom (rootTruncatedBoundarySeries P G h r θ) := by
  ext j
  simp only [taylor_coeff]
  have he : (fun z : ℂ => ∑ a ∈ Finset.range (⌊θ*(complexity h r:ℝ)⌋₊+1),
      WP.coeff (iteratedDeriv r (Phi P h)) a * z^a) =
      complexTruncatedSeriesPolynomial (taylor (iteratedDeriv r (Phi P h))) ⌊θ*(complexity h r:ℝ)⌋₊ := by
    funext z
    unfold complexTruncatedSeriesPolynomial
    apply Finset.sum_congr rfl
    intro a _
    rw [taylor_coeff]
  rw [he,complexTruncatedSeriesPolynomial_coeff,marked_zero_boundary_taylor P G h r hr]
  simp only [rootTruncatedBoundarySeries,PowerSeries.coeff_map,PowerSeries.coeff_mk,Complex.ofRealHom_eq_coe,
    boundarySeries]
  split_ifs <;> simp

private lemma taylor_finite_product {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) :
    taylor (fun z => ∏ i ∈ s, F i z) = ∏ i ∈ s, taylor (F i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf : AnalyticAt ℂ (F i) 0 := hF i (Finset.mem_insert_self i s)
    have hk : ∀ k ∈ s, AnalyticAt ℂ (F k) 0 := fun k hk => hF k (Finset.mem_insert_of_mem hk)
    have hs : AnalyticAt ℂ (fun z => ∏ k ∈ s, F k z) 0 := Finset.analyticAt_fun_prod _ hk
    simp only [Finset.prod_insert hi]
    rw [taylor_mul hf hs,ih hk]

private lemma marked_analytic_zero (g p : ℕ) : AnalyticAt ℂ (iteratedDeriv p (Phi P g)) 0 :=
  (marked_generating_analytic_disk P g p) 0 (by simpa using Analysis.xCritical_pos_parameter)

private lemma actual_allocation_numerator_real_coeff (h l v₀ w₀ : ℕ) (p g : Fin w₀ → ℕ)
    (hr : 1 ≤ l+2*v₀+∑ i,p i) (hp : ∀ i, 1 ≤ p i) (θ : ℝ) (n : ℕ) :
    realCoeff (allocationNumerator P h l v₀ w₀ p g θ) n =
      PowerSeries.coeff n (rootTruncatedBoundarySeries P G h (l+2*v₀+∑ i,p i) θ *
        (boundarySeries P G 0 1 (fun _ => 0))^l * (boundarySeries P G 0 2 (fun _ => 0))^v₀ *
        ∏ i, boundarySeries P G (g i) (p i) (fun _ => 0)) := by
  let r := l+2*v₀+∑ i,p i
  let A : ℂ → ℂ := fun z => ∑ a ∈ Finset.range (⌊θ*(complexity h r:ℝ)⌋₊+1),
    WP.coeff (iteratedDeriv r (Phi P h)) a*z^a
  let B := iteratedDeriv 1 (Phi P 0)
  let C := iteratedDeriv 2 (Phi P 0)
  let D := fun i : Fin w₀ => iteratedDeriv (p i) (Phi P (g i))
  have hA : AnalyticAt ℂ A 0 := by
    dsimp only [A]
    apply Finset.analyticAt_fun_sum
    intro a _
    fun_prop
  have hB : AnalyticAt ℂ B 0 := marked_analytic_zero P 0 1
  have hC : AnalyticAt ℂ C 0 := marked_analytic_zero P 0 2
  have hD : ∀ i ∈ (Finset.univ : Finset (Fin w₀)), AnalyticAt ℂ (D i) 0 :=
    fun i _ => marked_analytic_zero P (g i) (p i)
  have hD' : AnalyticAt ℂ (fun z => ∏ i, D i z) 0 := Finset.analyticAt_fun_prod _ hD
  have hE : taylor (allocationNumerator P h l v₀ w₀ p g θ) =
      taylor A*(taylor B)^l*(taylor C)^v₀*∏ i, taylor (D i) := by
    change taylor (fun z => A z*(B z)^l*(C z)^v₀*∏ i,D i z) = _
    rw [taylor_mul (f := fun z => A z*(B z)^l*(C z)^v₀) ((hA.mul (hB.pow l)).mul (hC.pow v₀)) hD',
      taylor_mul (f := fun z => A z*(B z)^l) (g := fun z => (C z)^v₀) (hA.mul (hB.pow l)) (hC.pow v₀),
      taylor_mul (g := fun z => (B z)^l) hA (hB.pow l),taylor_pow hB,taylor_pow hC,
      taylor_finite_product Finset.univ D hD]
  rw [root_truncated_taylor P G h r hr θ,marked_zero_boundary_taylor P G 0 1 le_rfl,
    marked_zero_boundary_taylor P G 0 2 (by omega)] at hE
  have hH (i : Fin w₀) := marked_zero_boundary_taylor P G (g i) (p i) (hp i)
  simp only [D,hH,←map_prod,←map_pow,←map_mul] at hE
  have he := congrArg (fun F : PowerSeries ℂ => (PowerSeries.coeff n F).re) hE
  simpa only [realCoeff,taylor_coeff,PowerSeries.coeff_map,Complex.ofRealHom_eq_coe,Complex.ofReal_re,r] using he

def orderedPenaltyGenus (h l v₀ w₀ : ℕ) (q : Fin w₀ → ℕ) : Fin ((l+v₀)+w₀+1) → ℕ :=
  Fin.cons h (Fin.append (Fin.append (fun _ : Fin l => 0) (fun _ : Fin v₀ => 0)) q)

def orderedPenaltyDegree (l v₀ w₀ : ℕ) (p : Fin w₀ → ℕ) : Fin ((l+v₀)+w₀+1) → ℕ :=
  Fin.cons (l+2*v₀+∑ i,p i) (Fin.append (Fin.append (fun _ : Fin l => 1) (fun _ : Fin v₀ => 2)) p)

private def markedZeroBoundaryCoefficient (g p m : ℕ) : ℝ := boundaryCoefficient P G g p (fun _ => 0) m

def orderedPenaltyAllocationTerm (g n h l v₀ w₀ : ℕ) (p q : Fin w₀ → ℕ) (θ : ℝ)
    (m : Fin ((l+v₀)+w₀+1) → ℕ) : ℝ :=
  let a := orderedPenaltyGenus h l v₀ w₀ q
  let b := orderedPenaltyDegree l v₀ w₀ p
  if m 0 ≤ ⌊θ*(complexity h (l+2*v₀+∑ i,p i):ℝ)⌋₊ then
    if ∀ i, Stable (a i) (b i+m i) then
      labeledGraphTerm P G g n a b m (fun _ _ => 0) (Fin.elim0 : Fin 0 → ℕ) Fin.elim0 Fin.elim0
        (fun i => Fin.elim0 i)
    else 0
  else 0

/-- The actual zero-boundary summed volume factor for an ordered list of
R.5 components, including all cusp multinomials and the root truncation. -/
def actualOrderedPenaltyZeroVolumeFactor (g n h l v₀ w₀ : ℕ) (p q : Fin w₀ → ℕ) (θ : ℝ) : ℝ :=
  (∑ m ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin ((l+v₀)+w₀+1))) n,
    orderedPenaltyAllocationTerm P G g n h l v₀ w₀ p q θ m) / allocationDivisor l v₀ w₀ p

/-- The original ordered zero-boundary volume factor is exactly the
coefficient expression of R.5. The geometric stabilizer inequality R.6
is the separate step relating ordered allocations to cut orbits. -/
theorem actual_ordered_penalty_zero_volume_factor_eq (g n h l v₀ w₀ : ℕ) (p q : Fin w₀ → ℕ) (θ : ℝ)
    (hn : 1 ≤ n) (hParent : Stable g n) (hr : 1 ≤ l+2*v₀+∑ i,p i) (hp : ∀ i, 1 ≤ p i)
    (hEuler : g+l+v₀+w₀ = h+(∑ i,q i)+(l+2*v₀+∑ i,p i)) :
    actualOrderedPenaltyZeroVolumeFactor P G g n h l v₀ w₀ p q θ =
      allocationCoefficientFactor P g n h l v₀ w₀ p q θ := by
  let r := l+2*v₀+∑ i,p i
  let a := orderedPenaltyGenus h l v₀ w₀ q
  let b := orderedPenaltyDegree l v₀ w₀ p
  let Γ : Fin ((l+v₀)+w₀+1) → PowerSeries ℝ := Fin.cons (rootTruncatedBoundarySeries P G h r θ)
    (Fin.append (Fin.append (fun _ : Fin l => boundarySeries P G 0 1 (fun _ => 0))
      (fun _ : Fin v₀ => boundarySeries P G 0 2 (fun _ => 0)))
      (fun i : Fin w₀ => boundarySeries P G (q i) (p i) (fun _ => 0)))
  have hProd : ∏ i, Γ i = rootTruncatedBoundarySeries P G h r θ *
      (boundarySeries P G 0 1 (fun _ => 0))^l*(boundarySeries P G 0 2 (fun _ => 0))^v₀*
        ∏ i, boundarySeries P G (q i) (p i) (fun _ => 0) := by
    simp [Γ,Fin.prod_univ_succ,Fin.prod_univ_add,mul_assoc]
  have hΓ (i : Fin ((l+v₀)+w₀)) (m : ℕ) : PowerSeries.coeff m (Γ i.succ) =
      markedZeroBoundaryCoefficient P G (a i.succ) (b i.succ) m := by
    have hGen : a i.succ = (Fin.append (Fin.append (fun _ : Fin l => (0:ℕ)) (fun _ : Fin v₀ => 0)) q) i := by
      simp only [a,orderedPenaltyGenus,Fin.cons_succ]
    have hDeg : b i.succ = (Fin.append (Fin.append (fun _ : Fin l => (1:ℕ)) (fun _ : Fin v₀ => 2)) p) i := by
      simp only [b,orderedPenaltyDegree,Fin.cons_succ]
    rw [hGen,hDeg]
    simp only [Γ,Fin.cons_succ]
    refine Fin.addCases ?_ ?_ i
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro k
        simp only [Fin.append_left]
        simp only [boundarySeries,PowerSeries.coeff_mk,markedZeroBoundaryCoefficient]
      · intro k
        simp only [Fin.append_left,Fin.append_right]
        simp only [boundarySeries,PowerSeries.coeff_mk,markedZeroBoundaryCoefficient]
    · intro j
      simp only [Fin.append_right]
      simp only [boundarySeries,PowerSeries.coeff_mk,markedZeroBoundaryCoefficient]
  have hRawEuler : (∑ i, (a i:ℤ))+(r:ℤ)+1=(g:ℤ)+((l+v₀)+w₀+1:ℕ) := by
    have he : (g:ℤ)+l+v₀+w₀=(h:ℤ)+(∑ i,(q i:ℤ))+(r:ℤ) := by
      exact_mod_cast hEuler
    simp [a,orderedPenaltyGenus,Fin.sum_univ_succ,Fin.sum_univ_add]
    omega
  have hSlots : ∑ i, (b i:ℤ)=2*(r:ℤ) := by
    simp [b,orderedPenaltyDegree,Fin.sum_univ_succ,Fin.sum_univ_add,r]
    ring
  let S := Finset.finsuppAntidiag (Finset.univ : Finset (Fin ((l+v₀)+w₀+1))) n
  have hSum : (∑ m ∈ S, orderedPenaltyAllocationTerm P G g n h l v₀ w₀ p q θ m) =
      ((n:ℝ)*(2*Real.pi^2)^(-(r:ℤ))) * (PowerSeries.coeff n (∏ i, Γ i) /
        realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
    rw [PowerSeries.coeff_prod, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmSum : ∑ i : Fin ((l+v₀)+w₀+1), (m i:ℤ) = (n:ℤ) := by
      exact_mod_cast (Finset.mem_finsuppAntidiag.mp hm).1
    have hProdM : ∏ i, PowerSeries.coeff (m i) (Γ i) =
      if m 0 ≤ ⌊θ*(complexity h r:ℝ)⌋₊ then ∏ i, boundaryCoefficient P G (a i) (b i) (fun _ => 0) (m i) else 0 := by
      rw [Fin.prod_univ_succ,show Γ 0 = rootTruncatedBoundarySeries P G h r θ from rfl]
      simp only [rootTruncatedBoundarySeries,PowerSeries.coeff_mk,hΓ]
      split_ifs
      · rw [Fin.prod_univ_succ]; rfl
      · simp
    rw [hProdM]
    unfold orderedPenaltyAllocationTerm
    change (if m 0 ≤ ⌊θ*(complexity h r:ℝ)⌋₊ then _ else _) = _
    split_ifs with hRoot hs
    · exact simple_labeled_term_normalization P G g n r a b m (fun _ _ => 0) hn hParent hs hRawEuler hSlots hmSum
    · rw [boundary_coefficient_product_unstable P G a b m (fun _ _ => 0) hs,zero_div,mul_zero]
    · rw [zero_div,mul_zero]
  unfold actualOrderedPenaltyZeroVolumeFactor allocationCoefficientFactor
  dsimp only
  rw [hSum,hProd, ←actual_allocation_numerator_real_coeff P G h l v₀ w₀ p q hr hp θ n]
  change _ = (n:ℝ)/((2*Real.pi^2)^r*allocationDivisor l v₀ w₀ p)*_/_
  rw [zpow_neg,zpow_natCast]
  simp only [div_eq_mul_inv,mul_inv]
  ring

/-- (R.5) for one complementary component is exactly the central
binomial cusp allocation and the reciprocal factorial of its parallel
cuffs, the two scalar factors in the physical dipole integral. -/
theorem actual_ordered_penalty_dipole_volume_eq
    (g n h q r : ℕ) (hParent : Stable g n) (θ : ℝ) :
    actualOrderedPenaltyZeroVolumeFactor P G g n h 0 0 1 (fun _ => r) (fun _ => q) θ =
      ∑ a ∈ Finset.range (n+1),
        if a ≤ ⌊θ*(complexity h r:ℝ)⌋₊ ∧ Stable h (r+a) ∧ Stable q (r+(n-a)) then
          (n.choose a:ℝ)*volumeModel P h (r+a)*volumeModel P q (r+(n-a)) /
            volumeModel P g n / (r.factorial:ℝ)
        else 0 := by
  let m (a : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (![a,n-a] : Fin 2 → ℕ)
  have hm (a : ℕ) : m a 0 = a ∧ m a 1 = n-a := by simp [m]
  have hM (z : Fin 2 →₀ ℕ) : z ∈ Finset.finsuppAntidiag Finset.univ n ↔ z 0 + z 1 = n := by
    rw [Finset.mem_finsuppAntidiag]
    simp [Fin.sum_univ_two]
  rw [actualOrderedPenaltyZeroVolumeFactor,Finset.sum_div]
  have hD : allocationDivisor 0 0 1 (fun _ => r) = (r.factorial:ℝ) := by
    simp [allocationDivisor]
  rw [hD]
  symm
  apply Finset.sum_bij (fun a _ => m a)
  · intro a ha
    rw [hM,(hm a).1,(hm a).2]
    have hh := Finset.mem_range.mp ha
    omega
  · intro a _ b _ hab
    simpa only [(hm a).1,(hm b).1] using congrArg (fun z : Fin 2 →₀ ℕ => z 0) hab
  · intro z hz
    have h := hM z |>.mp hz
    refine ⟨z 0,Finset.mem_range.mpr (by omega),?_⟩
    ext i
    fin_cases i
    · exact (hm (z 0)).1
    · change m (z 0) 1 = z 1
      rw [(hm (z 0)).2]
      omega
  · intro a ha
    have han : a ≤ n := by have hh := Finset.mem_range.mp ha; omega
    let ag : Fin 2 → ℕ := orderedPenaltyGenus h 0 0 1 (fun _ => q)
    let bg : Fin 2 → ℕ := orderedPenaltyDegree 0 0 1 (fun _ => r)
    have hag : ag 0 = h ∧ ag 1 = q := ⟨rfl,rfl⟩
    have hbg : bg 0 = r ∧ bg 1 = r := by
      exact ⟨by simp [bg,orderedPenaltyDegree],rfl⟩
    have hSt' : (∀ i : Fin 2, Stable (ag i) (bg i+m a i)) ↔
        Stable h (r+a) ∧ Stable q (r+(n-a)) := by
      rw [Fin.forall_fin_two]
      simp only [hag.1,hag.2,hbg.1,hbg.2,(hm a).1,(hm a).2]
    unfold orderedPenaltyAllocationTerm
    simp only [Fin.sum_univ_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add,(hm a).1]
    change (if a ≤ ⌊θ*(complexity h r:ℝ)⌋₊ ∧ Stable h (r+a) ∧ Stable q (r+(n-a)) then
        (n.choose a:ℝ)*volumeModel P h (r+a)*volumeModel P q (r+(n-a)) /
          volumeModel P g n / (r.factorial:ℝ) else 0) =
      (if a ≤ ⌊θ*(complexity h r:ℝ)⌋₊ then
        if ∀ i : Fin 2, Stable (ag i) (bg i+m a i) then
          labeledGraphTerm P G g n ag bg (m a) (fun _ _ => 0) (Fin.elim0 : Fin 0 → ℕ)
            Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) else 0 else 0) / (r.factorial:ℝ)
    by_cases hc : a ≤ ⌊θ*(complexity h r:ℝ)⌋₊
    · by_cases hs : Stable h (r+a) ∧ Stable q (r+(n-a))
      · simp only [hc,hs,hSt'.mpr hs,true_and,forall_const,ite_true]
        have hLength (i : Fin 2) :
            WP.Task2.CoefficientsWindows.extendBoundaryLengths (bg i + m a i)
              (fun _ : Fin (bg i) => (0:ℝ)) = fun _ => 0 := by
          funext j
          simp [WP.Task2.CoefficientsWindows.extendBoundaryLengths]
        unfold labeledGraphTerm carrierVolumeProduct exteriorVolumeProduct
        simp only [Finset.univ_eq_empty,Finset.prod_empty,one_mul,hLength]
        change _ = (n.factorial:ℝ)*(∏ i : Fin 2, wpVolume G (ag i) (bg i+m a i) (fun _ => 0)) /
          ((∏ i : Fin 2, ((m a i).factorial:ℝ))*cuspVolume G g n)/(r.factorial:ℝ)
        rw [Fin.prod_univ_two,Fin.prod_univ_two,hag.1,hag.2,hbg.1,hbg.2,(hm a).1,(hm a).2]
        change (n.choose a:ℝ)*volumeModel P h (r+a)*volumeModel P q (r+(n-a)) /
            volumeModel P g n / (r.factorial:ℝ) =
          (n.factorial:ℝ) * (cuspVolume G h (r+a)*cuspVolume G q (r+(n-a))) /
            ((a.factorial:ℝ)*((n-a).factorial:ℝ)*cuspVolume G g n) / (r.factorial:ℝ)
        rw [WP.Geometry.cuspVolume_eq_volumeModel P G _ _ hs.1,
          WP.Geometry.cuspVolume_eq_volumeModel P G _ _ hs.2,
          WP.Geometry.cuspVolume_eq_volumeModel P G _ _ hParent,Nat.cast_choose ℝ han]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      · simp [hc,hs,mt hSt'.mp hs]
    · simp [hc]

end WP.V5.DenseGeometry
