import Papers.WP.Proof.Local.SourceRootFunctional.Cusps
import Papers.WP.Proof.Spectral.V5CarrierBookkeepingStatements
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.CoefficientOrder

/-! The positive outside-cusp truncation in Appendix S of v5. The exterior
root retains its whole generating series. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Classical Topology

namespace WP.V5.RootFunctional

open Finset PowerSeries WP.External WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.GraphCoefficient WP.V5.Task2.CriticalMoving
open WP.Task2.CoefficientsWindows

universe u v

/-- Keep the coefficients in degrees at least `k`. -/
def keepDegrees (k : ℕ) (F : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => if k ≤ n then PowerSeries.coeff n F else 0

private theorem coeff_keepDegrees (k n : ℕ) (F : PowerSeries ℝ) :
    PowerSeries.coeff n (keepDegrees k F) = if k ≤ n then PowerSeries.coeff n F else 0 := by
  simp only [keepDegrees, PowerSeries.coeff_mk]

private theorem keepDegrees_shift (a k : ℕ) (F : PowerSeries ℝ) :
    keepDegrees (a + k) (PowerSeries.X ^ a * F) = PowerSeries.X ^ a * keepDegrees k F := by
  ext n
  rw [coeff_keepDegrees, coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases ha : a ≤ n
  · have h : a + k ≤ n ↔ k ≤ n - a := by omega
    simp only [ite_eq_left ha, h, coeff_keepDegrees]
  · have hk : ¬ a + k ≤ n := by omega
    simp [ha, hk]

private theorem root_product_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (root : ι) (F : ι → PowerSeries ℝ) (q n : ℕ) :
    PowerSeries.coeff n (F root * keepDegrees q (∏ i ∈ univ.erase root, F i)) =
      ∑ m ∈ finsuppAntidiag (univ : Finset ι) n,
        if q ≤ ∑ i ∈ univ.erase root, m i then ∏ i, PowerSeries.coeff (m i) (F i)
        else 0 := by
  classical
  let s : Finset ι := univ.erase root
  have hnot : root ∉ s := notMem_erase root univ
  have hins : insert root s = univ := insert_erase (mem_univ root)
  have hupdate (m : ι →₀ ℕ) (a : ℕ) :
      (∑ i ∈ s, (m.update root a) i) = ∑ i ∈ s, m i := by
    apply sum_congr rfl
    intro i hi
    simp [Finsupp.coe_update, ne_of_mem_of_not_mem hi hnot]
  let E (p : ℕ × ℕ) :
      {f // f ∈ finsuppAntidiag s p.2} ↪ (ι →₀ ℕ) :=
    ⟨fun f => f.val.update root p.1, by
      intro f g h
      apply Subtype.ext
      ext i
      by_cases hi : i = root
      · subst i
        have hf := (mem_finsuppAntidiag.mp f.property).2
        have hg := (mem_finsuppAntidiag.mp g.property).2
        rw [Finsupp.notMem_support_iff.mp (fun hh => hnot (hf hh)),
          Finsupp.notMem_support_iff.mp (fun hh => hnot (hg hh))]
      · simpa [Finsupp.coe_update, hi] using DFunLike.congr_fun h i⟩
  have hset : finsuppAntidiag (univ : Finset ι) n =
      (antidiagonal n).biUnion (fun p : ℕ × ℕ => (finsuppAntidiag s p.2).attach.map (E p)) := by
    rw [← hins, finsuppAntidiag_insert hnot]
  have hdis : (antidiagonal n : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p : ℕ × ℕ => (finsuppAntidiag s p.2).attach.map (E p)) := by
    intro p hp p' hp' hne
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨f, hf, hfz⟩ := mem_map.mp hz
    obtain ⟨g, hg, hgz⟩ := mem_map.mp hz'
    have hEq : (f.val.update root p.1) = g.val.update root p'.1 := hfz.trans hgz.symm
    have hfst : p.1 = p'.1 := by simpa using DFunLike.congr_fun hEq root
    apply hne
    exact Prod.ext hfst (by
      have hpa := mem_antidiagonal.mp hp
      have hpa' := mem_antidiagonal.mp hp'
      omega)
  change PowerSeries.coeff n (F root * keepDegrees q (∏ i ∈ s, F i)) = _
  rw [PowerSeries.coeff_mul, hset, sum_biUnion hdis]
  apply sum_congr rfl
  intro p hp
  simp only [sum_map, keepDegrees, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_prod]
  by_cases hc : q ≤ p.2
  · rw [ite_eq_left hc, mul_sum, ← sum_attach]
    apply sum_congr rfl
    intro f hf
    have hsum := (mem_finsuppAntidiag.mp f.property).1
    change PowerSeries.coeff p.1 (F root) * (∏ i ∈ s, PowerSeries.coeff (f.val i) (F i)) =
      if q ≤ ∑ i ∈ s, (f.val.update root p.1) i then
        ∏ i, PowerSeries.coeff ((f.val.update root p.1) i) (F i) else 0
    rw [hupdate, hsum, ite_eq_left hc]
    rw [← hins, prod_insert hnot]
    simp only [Finsupp.coe_update, Function.update_self]
    congr 1
    apply prod_congr rfl
    intro i hi
    simp [ne_of_mem_of_not_mem hi hnot]
  · rw [ite_eq_right hc, mul_zero]
    symm
    apply sum_eq_zero
    intro f hf
    have hsum := (mem_finsuppAntidiag.mp f.property).1
    change (if q ≤ ∑ i ∈ s, (f.val.update root p.1) i then
        ∏ i, PowerSeries.coeff ((f.val.update root p.1) i) (F i) else 0) = 0
    rw [hupdate, hsum, ite_eq_right hc]

private theorem cuspSeries_coeff_nonneg (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (cuspSeries P g p) := by
  simp only [cuspSeries, PowerSeries.coeff_mk]
  exact (marked_positiveJets P g p hp).coefficient_nonneg n |>.1

variable (D : ComplementaryAllocation)

/-- The minimum cusp count forced by stability before the exterior degree
is measured. It is two for planar leaves and one for planar degree two. -/
def forcedCusps (i : Fin D.blocks) : ℕ :=
  2 * (if i ∈ D.oneLeaves then 1 else 0) + (if i ∈ D.twoVertices then 1 else 0)

def outsideForcedCusps : ℕ := 2 * D.oneLeaves.card + D.twoVertices.card

def extraCuspThreshold (r : ℕ) : ℕ := ((r : ℤ) - D.baseDeficit - D.outsideTopology).toNat

/-- The outside series B_out of (S.6), before the forced cusp powers are
restored. Positive-degree stable vertices contribute their full phi series. -/
def outsideCuspSeries (P : PsiTheory) : PowerSeries ℝ :=
  ∏ i ∈ univ.erase D.root,
    PowerSeries.mk (fun n => PowerSeries.coeff (n + forcedCusps D i) (cuspSeries P (D.genus i) (D.degree i)))

/-- One exterior genus allocation's series in (S.6). The root is untouched. -/
def sublinearTruncatedSeries (P : PsiTheory) (r : ℕ) : PowerSeries ℝ :=
  cuspSeries P (D.genus D.root) (D.degree D.root) *
    (PowerSeries.X ^ outsideForcedCusps D * keepDegrees (extraCuspThreshold D r) (outsideCuspSeries D P))

private theorem forcedCusps_sum : (∑ i ∈ univ.erase D.root, forcedCusps D i) = outsideForcedCusps D := by
  have hr₁ : D.root ∉ D.oneLeaves := by
    intro h
    have h' := (mem_filter.mp h).2
    have h₀ := D.root_stable_before_cusps
    rw [h'.1, h'.2] at h₀
    omega
  have hr₂ : D.root ∉ D.twoVertices := by
    intro h
    have h' := (mem_filter.mp h).2
    have h₀ := D.root_stable_before_cusps
    rw [h'.1, h'.2] at h₀
    omega
  have hr₀ : forcedCusps D D.root = 0 := by simp [forcedCusps, hr₁, hr₂]
  rw [← add_zero (∑ i ∈ univ.erase D.root, forcedCusps D i), ← hr₀, sum_erase_add _ _ (mem_univ _)]
  simp [forcedCusps, outsideForcedCusps, sum_add_distrib, Nat.mul_comm]

/-- The forced cusp powers of exterior genus-zero vertices. -/
theorem cuspSeries_eq_forced_shift (P : PsiTheory) (i : Fin D.blocks) :
    cuspSeries P (D.genus i) (D.degree i) =
      PowerSeries.X ^ forcedCusps D i * PowerSeries.mk (fun n =>
        PowerSeries.coeff (n + forcedCusps D i) (cuspSeries P (D.genus i) (D.degree i))) := by
  ext n
  rw [coeff_X_pow_mul']
  by_cases hn : forcedCusps D i ≤ n
  · rw [ite_eq_left hn, PowerSeries.coeff_mk, Nat.sub_add_cancel hn]
  · rw [ite_eq_right hn]
    simp only [cuspSeries, PowerSeries.coeff_mk]
    apply cusp_coefficient_unstable
    simp only [forcedCusps, ComplementaryAllocation.oneLeaves, ComplementaryAllocation.twoVertices,
      mem_filter, mem_univ, true_and] at hn
    unfold Stable
    split_ifs at hn with h₁ h₂ h₂ <;> omega

private theorem outsideSeries_factor (P : PsiTheory) :
    (∏ i ∈ univ.erase D.root, cuspSeries P (D.genus i) (D.degree i)) =
      PowerSeries.X ^ outsideForcedCusps D * outsideCuspSeries D P := by
  calc
    _ = ∏ i ∈ univ.erase D.root, (PowerSeries.X ^ forcedCusps D i *
          PowerSeries.mk (fun n => PowerSeries.coeff (n + forcedCusps D i)
            (cuspSeries P (D.genus i) (D.degree i)))) :=
          prod_congr rfl (fun i _ => cuspSeries_eq_forced_shift D P i)
    _ = _ := by
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, forcedCusps_sum]
      rfl

/-- The paper's maximum of the full exterior factorial indices for the
chosen cusp labels. The topological root is independent of these labels. -/
def labelledDeficit (m : Fin D.blocks →₀ ℕ) : ℤ :=
  2 * (D.g : ℤ) + D.n - 3 -
    (univ.image fun i => D.topologicalIndex i + (m i : ℤ) - 1).max'
      ⟨_, mem_image.mpr ⟨D.root, mem_univ _, rfl⟩⟩

private theorem outside_degree_of_deficit (r : ℕ) (m : Fin D.blocks →₀ ℕ)
    (hm : m ∈ finsuppAntidiag univ (D.n - D.carrierCusps)) (ha : D.carrierCusps ≤ D.n)
    (hst : ∀ i, Stable (D.genus i) (D.degree i + m i)) (hr : (r : ℤ) ≤ labelledDeficit D m) :
    outsideForcedCusps D + extraCuspThreshold D r ≤ ∑ i ∈ univ.erase D.root, m i := by
  have hcusp : (∑ i, m i) + D.carrierCusps = D.n := by
    rw [(mem_finsuppAntidiag.mp hm).1, Nat.sub_add_cancel ha]
  let E : ComplementaryAllocation := { D with
    cusps := m
    cusp_budget := hcusp
    component_stable := fun i => by
      have h := hst i
      unfold Stable at h
      omega }
  have hsplit := E.deficit_split
  have hx : 0 ≤ E.extraCusps := hsplit.2.2.2.1
  have hbound := hsplit.2.2.2.2.2.2.2.2 (r : ℤ) (show (r : ℤ) ≤ E.deficit from hr)
  change (r : ℤ) - D.baseDeficit ≤ D.outsideTopology + E.extraCusps at hbound
  have hex : E.extraCusps = (↑(∑ i ∈ univ.erase D.root, m i) : ℤ) - outsideForcedCusps D := by
    change (∑ i ∈ univ.erase D.root, (m i : ℤ)) - 2 * D.oneLeaves.card - D.twoVertices.card = _
    unfold outsideForcedCusps
    push_cast
    ring
  rw [hex] at hx hbound
  unfold extraCuspThreshold
  omega

/-- (S.6) at the original coefficient: relaxing the full deficit to the
root-based constraint and multiplying the untruncated root series gives an
upper bound for the sum over the original stable labeled allocations. -/
theorem sublinear_tail_numerator_le (P : PsiTheory) (r : ℕ) (ha : D.carrierCusps ≤ D.n) :
    (∑ m ∈ finsuppAntidiag univ (D.n - D.carrierCusps),
      if (∀ i, Stable (D.genus i) (D.degree i + m i)) ∧ (r : ℤ) ≤ labelledDeficit D m then
        ∏ i, PowerSeries.coeff (m i) (cuspSeries P (D.genus i) (D.degree i)) else 0) ≤
      PowerSeries.coeff (D.n - D.carrierCusps) (sublinearTruncatedSeries D P r) := by
  unfold sublinearTruncatedSeries
  rw [← keepDegrees_shift, ← outsideSeries_factor,
    root_product_coeff D.root (fun i => cuspSeries P (D.genus i) (D.degree i))]
  apply sum_le_sum
  intro m hm
  have hnonneg : 0 ≤ ∏ i, PowerSeries.coeff (m i) (cuspSeries P (D.genus i) (D.degree i)) := by
    apply prod_nonneg
    intro i _
    exact cuspSeries_coeff_nonneg P (D.genus i) (D.degree i) (D.degree_pos i) (m i)
  split_ifs with h h' h'
  · exact le_rfl
  · exact (h' (outside_degree_of_deficit D r m hm ha h.1 h.2)).elim
  · exact hnonneg
  · exact le_rfl

private theorem root_complexity_bound (hg : 2 * D.carrierGenus + D.slots ≤ D.g) :
    D.g / D.blocks ≤ complexity (D.genus D.root) (D.degree D.root) := by
  have hH : (D.g : ℤ) ≤ D.H := by
    rw [D.deficit_split.1]
    have h : (2 * D.carrierGenus + D.slots : ℕ) ≤ D.g := hg
    omega
  have hroot : 1 ≤ D.topologicalIndex D.root := D.root_stable_before_cusps
  have hc : (D.stableVertices.card : ℤ) ≤ D.blocks := by
    exact_mod_cast (show D.stableVertices.card ≤ D.blocks from by
      simpa only [Fintype.card_fin] using D.stableVertices.card_le_univ)
  have hupper : D.H ≤ (D.blocks : ℤ) * D.topologicalIndex D.root := calc
    _ ≤ ∑ _i ∈ D.stableVertices, D.topologicalIndex D.root :=
      sum_le_sum (fun i _ => D.root_maximal i)
    _ = (D.stableVertices.card : ℤ) * D.topologicalIndex D.root := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by omega)
  have he : (complexity (D.genus D.root) (D.degree D.root) : ℤ) = D.topologicalIndex D.root := by
    unfold complexity
    unfold ComplementaryAllocation.topologicalIndex at hroot ⊢
    omega
  have hn : D.g ≤ D.blocks * complexity (D.genus D.root) (D.degree D.root) := by
    exact_mod_cast (show (D.g : ℤ) ≤ (D.blocks : ℤ) *
      (complexity (D.genus D.root) (D.degree D.root) : ℤ) from by rw [he]; exact hH.trans hupper)
  exact Nat.div_le_of_le_mul hn

private theorem root_series_factorization (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p)
    (hst : Stable g p) : cuspSeries P g p = (cuspSeries P 0 3) ^ complexity g p *
      Analysis.realTaylor (convolutionR P g p) := by
  let k := complexity g p
  have hsmall : ‖(0 : ℂ)‖ < xCritical := by simp [Analysis.xCritical_pos_parameter]
  have hv : AnalyticAt ℂ (universalV P) 0 := by
    change AnalyticAt ℂ (iteratedDeriv 3 (Phi P 0)) 0
    simpa only [iteratedDeriv_eq_iterate] using (Phi_analyticAt_open_disk P 0 0 hsmall).iterated_deriv 3
  have hvCoeffs : Analysis.RealCoefficients (universalV P) := fun n =>
    (PositiveConvolution.universalV_positiveJets P |>.coefficient_nonneg n).2
  have hr := PositiveConvolution.convolutionR_analyticAt_disk P g p 0 hsmall
  have hrCoeffs : Analysis.RealCoefficients (convolutionR P g p) := fun n =>
    (PositiveConvolution.convolutionR_positiveJets P g p hp hst |>.coefficient_nonneg n).2
  have heq : iteratedDeriv p (Phi P g) =ᶠ[𝓝 0]
      (fun z : ℂ => universalV P z ^ k * convolutionR P g p z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Analysis.xCritical_pos_parameter] with z hz
    exact marked_exact_factorization P g p z (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hT : cuspSeries P g p = Analysis.realTaylor
      (fun z : ℂ => universalV P z ^ k * convolutionR P g p z) := by
    ext n
    simp only [cuspSeries, PowerSeries.coeff_mk, realCoeff, WP.coeff,
      heq.iteratedDeriv_eq]
  have hvPow : AnalyticAt ℂ (fun z => universalV P z ^ k) 0 := hv.pow k
  rw [hT, Analysis.realTaylor_mul hvPow hr (Analysis.realCoefficients_pow hv hvCoeffs k) hrCoeffs,
    Analysis.realTaylor_pow hv hvCoeffs]
  rfl

/-- The truncation leaves the common positive convolution factor
`V^(floor(g/b))` on the same actual root series. -/
theorem sublinear_truncated_positive_factor (P : PsiTheory) (r : ℕ)
    (hg : 2 * D.carrierGenus + D.slots ≤ D.g) :
    ∃ R : PowerSeries ℝ, (∀ n, 0 ≤ PowerSeries.coeff n R) ∧
      sublinearTruncatedSeries D P r = (cuspSeries P 0 3) ^ (D.g / D.blocks) * R := by
  let g := D.genus D.root
  let p := D.degree D.root
  let h := complexity g p
  let q := D.g / D.blocks
  let V := cuspSeries P 0 3
  let A := Analysis.realTaylor (convolutionR P g p)
  let B := PowerSeries.X ^ outsideForcedCusps D * keepDegrees (extraCuspThreshold D r)
    (outsideCuspSeries D P)
  have hp : 1 ≤ p := D.degree_pos D.root
  have hst : Stable g p := by
    have h := D.root_stable_before_cusps
    dsimp [g, p]
    unfold Stable
    omega
  have hqh : q ≤ h := root_complexity_bound D hg
  have hV : ∀ n, 0 ≤ PowerSeries.coeff n V := cuspSeries_coeff_nonneg P 0 3 (by norm_num)
  have hpow (t : ℕ) : ∀ n, 0 ≤ PowerSeries.coeff n (V ^ t) := by
    induction t with
    | zero => intro n; simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
    | succ t ht => rw [pow_succ]; exact coeff_mul_nonnegative _ _ ht hV
  have hA (n : ℕ) : 0 ≤ PowerSeries.coeff n A := by
    simpa only [A, Analysis.realTaylor_coeff] using
      (PositiveConvolution.convolutionR_positiveJets P g p hp hst).coefficient_nonneg n |>.1
  have hB : ∀ n, 0 ≤ PowerSeries.coeff n B := by
    intro n
    dsimp [B]
    rw [coeff_X_pow_mul']
    split_ifs
    · rw [coeff_keepDegrees]
      split_ifs
      · apply coeff_prod_nonnegative
        intro i _ j
        simp only [PowerSeries.coeff_mk]
        exact cuspSeries_coeff_nonneg P (D.genus i) (D.degree i) (D.degree_pos i) _
      · exact le_rfl
    · exact le_rfl
  refine ⟨(V ^ (h - q) * A) * B,
    coeff_mul_nonnegative _ _ (coeff_mul_nonnegative _ _ (hpow _) hA) hB, ?_⟩
  change cuspSeries P g p * B = V ^ q * ((V ^ (h - q) * A) * B)
  rw [root_series_factorization P g p hp hst]
  change (V ^ h * A) * B = V ^ q * ((V ^ (h - q) * A) * B)
  have hsum : q + (h - q) = h := by omega
  calc
    _ = ((V ^ q * V ^ (h - q)) * A) * B := by rw [← pow_add, hsum]
    _ = _ := by simp only [mul_assoc]

/-- A finite sum over the original exterior genus allocations of a fixed
pattern keeps the same positive convolution factor. -/
theorem sum_sublinear_truncated_positive_factor {ι : Type*} (s : Finset ι)
    (data : ι → ComplementaryAllocation) (P : PsiTheory) (r g b : ℕ)
    (hCommon : ∀ i ∈ s, (data i).g = g ∧ (data i).blocks = b)
    (hg : ∀ i ∈ s, 2 * (data i).carrierGenus + (data i).slots ≤ g) :
    ∃ R : PowerSeries ℝ, (∀ n, 0 ≤ PowerSeries.coeff n R) ∧
      (∑ i ∈ s, sublinearTruncatedSeries (data i) P r) = (cuspSeries P 0 3) ^ (g / b) * R := by
  have h (i : s) : ∃ R : PowerSeries ℝ, (∀ n, 0 ≤ PowerSeries.coeff n R) ∧
      sublinearTruncatedSeries (data i) P r = (cuspSeries P 0 3) ^ (g / b) * R := by
    obtain ⟨R, hpos, hfac⟩ := sublinear_truncated_positive_factor (data i) P r
      (by simpa only [(hCommon i i.property).1] using hg i i.property)
    exact ⟨R, hpos, by simpa only [(hCommon i i.property).1, (hCommon i i.property).2] using hfac⟩
  choose R hpos hfac using h
  refine ⟨∑ i ∈ s.attach, R i, ?_, ?_⟩
  · intro n
    rw [map_sum]
    exact sum_nonneg fun i _ => hpos i n
  · rw [← sum_attach, mul_sum]
    exact sum_congr rfl fun i _ => hfac i

/-- The original deficit-filtered sum in (S.7), with the physical cusp
volumes and label multinomial. Each original label allocation occurs once. -/
def sublinearTailWeight (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (r : ℕ) : ℝ :=
  ∑ m ∈ finsuppAntidiag univ (D.n - D.carrierCusps),
    if (∀ i, Stable (D.genus i) (D.degree i + m i)) ∧ (r : ℤ) ≤ labelledDeficit D m then
      ((D.n.factorial : ℝ) / ((D.carrierCusps.factorial : ℝ) * ∏ i, ((m i).factorial : ℝ))) *
        (cuspVolume G D.carrierGenus (D.carrierCusps + D.slots) *
          ∏ i, cuspVolume G (D.genus i) (D.degree i + m i)) / cuspVolume G D.g D.n
    else 0

/-- The exact (S.7) normalization after the positive truncation (S.6).
The bound is on the original genus and label allocation, with the same WP
volumes, exponent of `2π²`, and parent coefficient as the exact identity. -/
theorem sublinear_label_dictionary_truncated (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (r : ℕ) (hn : 1 ≤ D.n) (hParent : Stable D.g D.n) :
    sublinearTailWeight D P G r ≤
      ((D.n : ℝ) * (2 * Real.pi ^ 2) ^ ((D.selfPairs : ℤ) - D.slots) / (D.carrierCusps.factorial : ℝ)) *
        (cuspVolume G D.carrierGenus (D.carrierCusps + D.slots) /
          (2 * Real.pi ^ 2) ^ dimension D.carrierGenus (D.carrierCusps + D.slots)) *
          (PowerSeries.coeff (D.n - D.carrierCusps) (sublinearTruncatedSeries D P r) /
            realCoeff (iteratedDeriv 1 (Phi P D.g)) (D.n - 1)) := by
  let V₀ := cuspVolume G D.carrierGenus (D.carrierCusps + D.slots)
  let A := ((D.n : ℝ) * (2 * Real.pi ^ 2) ^ ((D.selfPairs : ℤ) - D.slots) /
      (D.carrierCusps.factorial : ℝ)) *
    normalizedFunctional D.carrierGenus D.carrierCusps D.slots V₀
  let den := realCoeff (iteratedDeriv 1 (Phi P D.g)) (D.n - 1)
  have ha : D.carrierCusps ≤ D.n := by have h := D.cusp_budget; omega
  have hs₀ : Stable D.carrierGenus (D.carrierCusps + D.slots) := by
    have h := D.carrier_stable
    unfold Stable
    omega
  have hEuler : (∑ i, (D.genus i : ℤ)) + D.carrierGenus + D.slots - D.selfPairs = (D.g : ℤ) + D.blocks := by
    rw [D.genus_budget]
    ring
  have hSlots : (∑ i, (D.degree i : ℤ)) = (D.slots : ℤ) - 2 * D.selfPairs := by
    have hc : (∑ i, (D.degree i : ℤ)) + 2 * D.selfPairs = D.slots := by exact_mod_cast D.slot_budget
    omega
  have hzero (p m : ℕ) :
      extendBoundaryLengths (p + m) (fun _ : Fin p => (0 : ℝ)) = fun _ => 0 := by
    funext i
    simp [extendBoundaryLengths]
  have hden : 0 < den := by
    have h : (D.n - 1) + 1 = D.n := by omega
    exact marked_coefficient_pos P D.g 1 (D.n - 1) (by norm_num) (by simpa only [h] using hParent)
  have hA : 0 ≤ A := by
    dsimp [A, V₀, normalizedFunctional, cuspVolume, wpVolume]
    positivity
  let coef (m : Fin D.blocks →₀ ℕ) :=
    if (∀ i, Stable (D.genus i) (D.degree i + m i)) ∧ (r : ℤ) ≤ labelledDeficit D m then
      ∏ i, PowerSeries.coeff (m i) (cuspSeries P (D.genus i) (D.degree i)) else 0
  have hExact : sublinearTailWeight D P G r =
      A * ((∑ m ∈ finsuppAntidiag univ (D.n - D.carrierCusps), coef m) / den) := by
    rw [sublinearTailWeight, Finset.sum_div, Finset.mul_sum]
    apply sum_congr rfl
    intro m hm
    dsimp only [coef]
    split_ifs with hs
    · have hCUSPS : (∑ i, (m i : ℤ)) + D.carrierCusps = D.n := by
        have hsum : (∑ i, m i) + D.carrierCusps = D.n := by
          rw [(mem_finsuppAntidiag.mp hm).1, Nat.sub_add_cancel ha]
        exact_mod_cast hsum
      have hterm := actual_signed_term_normalization P G D.g D.n D.carrierGenus D.carrierCusps
        D.slots D.selfPairs D.blocks D.genus D.degree m (fun _ _ => 0) V₀
        hn hParent hs.1 hs₀ hEuler hSlots hCUSPS
      have hcoef (i : Fin D.blocks) :
          boundaryCoefficient P G (D.genus i) (D.degree i) (fun _ => 0) (m i) =
            PowerSeries.coeff (m i) (cuspSeries P (D.genus i) (D.degree i)) := by
        simp only [boundaryCoefficient, ite_eq_left (hs.1 i), hzero, cuspSeries, PowerSeries.coeff_mk]
        exact (cusp_coefficient_geometric P G (D.genus i) (D.degree i) (m i) (hs.1 i)).symm
      simp_rw [hcoef] at hterm
      rw [← hterm]
      unfold labelledFunctionalTerm
      simp_rw [hzero]
      change _ = V₀ * (D.n.factorial : ℝ) * (∏ i, cuspVolume G (D.genus i) (D.degree i + m i)) /
        ((D.carrierCusps.factorial : ℝ) * (∏ i, ((m i).factorial : ℝ)) * cuspVolume G D.g D.n)
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · simp
  change sublinearTailWeight D P G r ≤ A * (PowerSeries.coeff (D.n - D.carrierCusps)
    (sublinearTruncatedSeries D P r) / den)
  rw [hExact]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sublinear_tail_numerator_le D P r ha) hden.le) hA

/-- Summing over the exterior genus allocations of a fixed carrier and
pattern retains a single (S.7) prefactor and a single parent coefficient. -/
theorem sum_sublinear_label_dictionary_truncated {ι : Type*} (s : Finset ι)
    (data : ι → ComplementaryAllocation) (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (r g n h a k sigma : ℕ) (hn : 1 ≤ n) (hParent : Stable g n)
    (hCommon : ∀ i ∈ s,
      ((data i).g, (data i).n, (data i).carrierGenus, (data i).carrierCusps,
        (data i).slots, (data i).selfPairs) = (g, n, h, a, k, sigma)) :
    (∑ i ∈ s, sublinearTailWeight (data i) P G r) ≤
      ((n : ℝ) * (2 * Real.pi ^ 2) ^ ((sigma : ℤ) - k) / (a.factorial : ℝ)) *
        (cuspVolume G h (a + k) / (2 * Real.pi ^ 2) ^ dimension h (a + k)) *
          (PowerSeries.coeff (n - a) (∑ i ∈ s, sublinearTruncatedSeries (data i) P r) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1)) := by
  rw [map_sum, Finset.sum_div, Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have hdata := hCommon i hi
  simp only [Prod.mk.injEq] at hdata
  obtain ⟨hg, hn', hh, ha, hk, hσ⟩ := hdata
  have hBound := sublinear_label_dictionary_truncated (data i) P G r
    (by simpa only [hn'] using hn) (by simpa only [hg, hn'] using hParent)
  simpa only [hg, hn', hh, ha, hk, hσ] using hBound

end WP.V5.RootFunctional
