import Papers.WP.Proof.Spectral.Huang.LeadingVolume.ShiftedScalarOriginalScale
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.BoundaryShiftRemainder
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.ShiftedBoundaryScalarProduct

/-! After the scalar product, inversion of the actual sequence identifies the
local shifted coefficients. The only additional analytic input is the
all-order, degree-weighted expansion of the actual boundary volume. -/

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.HigherOrder WP.V5.Spectral.RetainedProof PowerSeries Finset Filter
open scoped Topology

def PhysicalBoundaryLinearExpansion {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) : Prop :=
  ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℕ, 1 ≤ p → ∀ x : Fin p → ℝ, (∀ i, 0 ≤ x i) →
    ∃ T : Series, ∀ J g : ℕ, 1 ≤ J →
      let A := ((c*(J+1):ℕ):ℝ)^c*((p:ℝ)+1)
      let R := A*(1+∑ i,x i)^2
      let E := Real.exp ((∑ i,x i)/2)
      A ≤ (g:ℝ) →
      (∀ j ≤ J, |PowerSeries.coeff j T| ≤ E*R^j) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        |wpVolume G g p x / cuspVolume G g p - truncationValue T k (1/(g:ℝ))| ≤
          E*(R/(g:ℝ))^k)

def PhysicalBoundaryLinearExpansionOn {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (orders : ℕ → Prop) : Prop :=
  ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℕ, 1 ≤ p → ∀ x : Fin p → ℝ, (∀ i, 0 ≤ x i) →
    ∃ T : Series, ∀ J g : ℕ, 1 ≤ J → orders J →
      let A := ((c*(J+1):ℕ):ℝ)^c*((p:ℝ)+1)
      let R := A*(1+∑ i,x i)^2
      let E := Real.exp ((∑ i,x i)/2)
      A ≤ (g:ℝ) →
      (∀ j ≤ J, |PowerSeries.coeff j T| ≤ E*R^j) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        |wpVolume G g p x / cuspVolume G g p - truncationValue T k (1/(g:ℝ))| ≤
          E*(R/(g:ℝ))^k)

private theorem weighted_shift_coeff {T : Series} {c R E : ℝ} (hE : 0 < E)
    (hc : |c| ≤ R) {J : ℕ} (h : ∀ j ≤ J, |PowerSeries.coeff j T| ≤ E*R^j) :
    ∀ j ≤ J, |PowerSeries.coeff j (complexityShift c T)| ≤ E*(4*R)^j := by
  let F := PowerSeries.C E⁻¹*T
  have hF (j : ℕ) (hj : j ≤ J) : |PowerSeries.coeff j F| ≤ R^j := by
    unfold F
    rw [PowerSeries.coeff_C_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hE.le)]
    have hh := mul_le_mul_of_nonneg_left (h j hj) (inv_nonneg.mpr hE.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hE.ne', one_mul] at hh
  intro j hj
  have hh := scalar_shift_coefficient_bound F c R ((abs_nonneg c).trans hc) hc J hF j hj
  unfold F at hh
  rw [WP.HigherOrder.V5.complexityShift_C_mul, PowerSeries.coeff_C_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hE.le), ← div_eq_inv_mul] at hh
  simpa only [mul_comm] using (div_le_iff₀ hE).mp hh

private theorem scalar_boundary_budget (s b n H δ J : ℕ) (hs : 2 ≤ s) (hb : 2 ≤ b)
    (hδ : 1 ≤ δ) :
    let L := J+H+δ+1
    let m := max s b
    let B := ((m*L:ℕ):ℝ)^m*((n:ℝ)+1)
    let C := m+8
    (2:ℝ) ≤ B ∧ (L:ℝ) ≤ B ∧
    ((s*L:ℕ):ℝ)^s*((n:ℝ)+1) ≤ B ∧
    ((b*(J+2):ℕ):ℝ)^b*((n:ℝ)+1) ≤ B ∧
    128*(L:ℝ)*B ≤ ((C*L:ℕ):ℝ)^C*((n:ℝ)+1) := by
  dsimp only
  let L := J+H+δ+1
  let m := max s b
  let B := ((m*L:ℕ):ℝ)^m*((n:ℝ)+1)
  let C := m+8
  change _ ≤ B ∧ _ ≤ B ∧ _ ≤ B ∧ _ ≤ B ∧ 128*(L:ℝ)*B ≤ _
  have hL : 2 ≤ L := by unfold L; omega
  have hm : 2 ≤ m := hs.trans (le_max_left _ _)
  have hC : m ≤ C := by unfold C; omega
  have hmL : 1 ≤ ((m*L:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ m*L from Nat.mul_pos (by omega) (by omega))
  have hCL : 1 ≤ ((C*L:ℕ):ℝ) := by
    have hCpos : 0 < C := by omega
    exact_mod_cast (show 1 ≤ C*L from Nat.mul_pos hCpos (by omega))
  have hn1 : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL_B : (L:ℝ) ≤ B := by
    calc
      _ ≤ ((m*L:ℕ):ℝ) := by
        exact_mod_cast (show L ≤ m*L from le_mul_of_one_le_left (Nat.zero_le _) (by omega))
      _ ≤ ((m*L:ℕ):ℝ)^m := by simpa only [pow_one] using pow_le_pow_right₀ hmL (by omega : 1 ≤ m)
      _ ≤ B := le_mul_of_one_le_right (by positivity) hn1
  have hBase (a k : ℕ) (ha : a ≤ m) (hk : k ≤ L) :
      ((a*k:ℕ):ℝ)^a*((n:ℝ)+1) ≤ B := by
    have he : ((a*k:ℕ):ℝ) ≤ ((m*L:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul ha hk
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) he a).trans (pow_le_pow_right₀ hmL ha))
      (by positivity)
  refine ⟨(by exact_mod_cast hL : (2:ℝ) ≤ L).trans hL_B, hL_B,
    hBase s L (le_max_left _ _) le_rfl,
    hBase b (J+2) (le_max_right _ _) (by unfold L; omega), ?_⟩
  have hC1 : (128:ℝ) ≤ ((C:ℝ)^8) := by
    have hC2 : (2:ℝ) ≤ C := by exact_mod_cast (hm.trans hC)
    exact (by norm_num : (128:ℝ) ≤ 2^8).trans (pow_le_pow_left₀ (by norm_num) hC2 8)
  have hL8 : (L:ℝ) ≤ (L:ℝ)^8 := by
    simpa only [pow_one] using pow_le_pow_right₀
      (show (1:ℝ) ≤ L by exact_mod_cast (show 1 ≤ L by omega)) (by omega : 1 ≤ (8:ℕ))
  have h1 : 128*(L:ℝ) ≤ ((C*L:ℕ):ℝ)^8 := by
    push_cast
    rw [mul_pow]
    exact mul_le_mul hC1 hL8 (by positivity) (by positivity)
  have h2 : ((m*L:ℕ):ℝ)^m ≤ ((C*L:ℕ):ℝ)^m := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact_mod_cast Nat.mul_le_mul_right L hC
  change 128*(L:ℝ)*B ≤ ((C*L:ℕ):ℝ)^C*((n:ℝ)+1)
  calc
    _ = (128*(L:ℝ)*((m*L:ℕ):ℝ)^m)*((n:ℝ)+1) := by unfold B; ring
    _ ≤ (((C*L:ℕ):ℝ)^8 * ((C*L:ℕ):ℝ)^m)*((n:ℝ)+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
        (by positivity)
    _ = _ := by rw [← pow_add, show 8+m=C by unfold C; omega]

private theorem shifted_volume_normalized_expansion_of_boundary {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (orders : ℕ → Prop)
    (hBoundary : PhysicalBoundaryLinearExpansionOn G orders) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ H δ n z ℓ : ℕ, ∀ x : Fin ℓ → ℝ,
      1 ≤ δ → 1 ≤ z+ℓ → z+ℓ+δ=n+2*H → (∀ i, 0 ≤ x i) →
      ∃ F : Series, ∀ J g : ℕ, orders (J+1) →
        let L := J+H+δ+1
        let R := ((c*L:ℕ):ℝ)^c*((n:ℝ)+1)*(1+∑ i,x i)^2
        let E := Real.exp ((∑ i,x i)/2)
        ((c*L:ℕ):ℝ)^c*((n:ℝ)+1) ≤ (g:ℝ) →
        (∀ j ≤ J, |PowerSeries.coeff j F| ≤ E*R^j) ∧
        |(8*Real.pi^2)^δ*(g:ℝ)^δ*localShiftedRatio G n H z ℓ x g -
          truncationValue F (J+1) (1/(g:ℝ))| ≤ E*(R/(g:ℝ))^(J+1) := by
  obtain ⟨cs, hcs, hs⟩ := actual_shifted_scalar_expansion G
  obtain ⟨cb, hcb, hb⟩ := hBoundary
  let m := max cs cb
  let c := m+8
  refine ⟨c, by unfold c; omega, ?_⟩
  intro H δ n z ℓ x hδ hp hDim hx
  let p := z+ℓ
  let y := carrierBoundaryLengths z x
  have hy : ∀ i, 0 ≤ y i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [y,carrierBoundaryLengths]
    · simpa only [y,carrierBoundaryLengths,Fin.append_right] using hx j
  have hSum : (∑ i,y i)=∑ i,x i := by
    rw [Fin.sum_univ_add]
    simp only [y,carrierBoundaryLengths,Fin.append_left,Fin.append_right,sum_const_zero,zero_add]
  obtain ⟨F,hF⟩ := hs n H p δ hp hDim
  obtain ⟨T,hT⟩ := hb p hp y hy
  refine ⟨complexityShift H T*F, ?_⟩
  intro J g hOrder
  dsimp only
  intro hg
  let L := J+H+δ+1
  let w := (1+∑ i,x i)^2
  let E := Real.exp ((∑ i,x i)/2)
  let B := ((m*L:ℕ):ℝ)^m*((n:ℝ)+1)
  let R := ((c*L:ℕ):ℝ)^c*((n:ℝ)+1)*w
  let A := ((cb*((J+1)+1):ℕ):ℝ)^cb*((p:ℝ)+1)
  let R₀ := 2*(L:ℝ)*B*w
  let Rₛ := ((cs*L:ℕ):ℝ)^cs*((n:ℝ)+1)
  let u := (8*Real.pi^2)^δ*(g:ℝ)^δ *
    (cuspVolume G (g-H) p / cuspVolume G g n)
  let b := wpVolume G (g-H) p y / cuspVolume G (g-H) p
  have hE : 0 < E := by positivity
  have hX : 0 ≤ ∑ i,x i := sum_nonneg fun i _ => hx i
  have hw : 1 ≤ w := by unfold w; nlinarith only [hX,sq_nonneg (∑ i,x i)]
  obtain ⟨hB,hBL,hS,hBt,hBudget⟩ := scalar_boundary_budget cs cb n H δ J hcs hcb hδ
  change (2:ℝ) ≤ B at hB
  change (L:ℝ) ≤ B at hBL
  change Rₛ ≤ B at hS
  change 128*(L:ℝ)*B ≤ ((c*L:ℕ):ℝ)^c*((n:ℝ)+1) at hBudget
  have hBudgetG := hBudget.trans hg
  have hLR : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by unfold L; omega)
  have hHL : (H:ℝ)+1 ≤ L := by exact_mod_cast (show H+1 ≤ L by unfold L; omega)
  have hLg : 4*(L:ℝ) ≤ (g:ℝ) := by
    have he := mul_le_mul_of_nonneg_left hB (show 0 ≤ 128*(L:ℝ) by positivity)
    nlinarith only [he,hBudgetG,hLR]
  have hgLarge : 2*H+4 ≤ g := by
    exact_mod_cast (show 2*(H:ℝ)+4 ≤ (g:ℝ) by linarith)
  have hg0 : 0 < (g:ℝ) := by linarith
  have hT0 : 0 < ((g-H:ℕ):ℝ) := by exact_mod_cast (show 0 < g-H by omega)
  have hSub : ((g-H:ℕ):ℝ) = (g:ℝ)-(H:ℝ) := Nat.cast_sub (by omega)
  have hHalf : (g:ℝ) ≤ 2*((g-H:ℕ):ℝ) := by rw [hSub]; linarith
  have hHp : (p:ℝ)+1 ≤ 2*(L:ℝ)*((n:ℝ)+1) := by
    have hpc : p ≤ n+2*H := by unfold p; omega
    have hpc' : (p:ℝ) ≤ ((n+2*H:ℕ):ℝ) := by exact_mod_cast hpc
    push_cast at hpc'
    nlinarith only [hpc',hHL,hLR,mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (show 0 ≤ (L:ℝ)-1 by linarith)]
  have hA : A ≤ 2*(L:ℝ)*B := by
    unfold A
    have hm0 : 0 ≤ ((cb*((J+1)+1):ℕ):ℝ)^cb := by positivity
    have he := mul_le_mul_of_nonneg_left hHp hm0
    have hBt' : ((cb*((J+1)+1):ℕ):ℝ)^cb*((n:ℝ)+1) ≤ B := hBt
    apply he.trans
    have hmul := mul_le_mul_of_nonneg_left hBt' (show 0 ≤ 2*(L:ℝ) by positivity)
    convert hmul using 1
    ring
  have hTw : A ≤ ((g-H:ℕ):ℝ) := by
    have hA2 : 2*A ≤ (g:ℝ) := by
      nlinarith only [hA,hBudgetG,mul_nonneg (show 0 ≤ (L:ℝ) by positivity)
        (show 0 ≤ B by linarith)]
    linarith only [hA2,hHalf]
  have hSw : Rₛ ≤ (g:ℝ) := by
    refine hS.trans ((le_mul_of_one_le_left (by linarith : 0 ≤ B) ?_).trans hBudgetG)
    linarith
  have hSR₀ : Rₛ ≤ R₀ := by
    refine hS.trans ((le_mul_of_one_le_left (by linarith : 0 ≤ B) ?_).trans
      (le_mul_of_one_le_right (by positivity) hw))
    linarith
  have hR0 : 0 ≤ R₀ := by unfold R₀; positivity
  have hHS : |(H:ℝ)| ≤ R₀ := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have he := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2*(L:ℝ) by positivity)
    have hHw : (H:ℝ) ≤ 2*(L:ℝ)*B := by nlinarith only [he,hHL,hLR]
    exact hHw.trans (le_mul_of_one_le_right (by positivity) hw)
  obtain ⟨hTC,hTR⟩ := hT (J+1) (g-H) (by omega) hOrder hTw
  have hTrue := hF J g hSw
  have hC (j : ℕ) (hj : j ≤ J+1) : |PowerSeries.coeff j T| ≤ E*R₀^j := by
    apply (hTC j hj).trans
    rw [hSum]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hA (by positivity)) j) hE.le
  have hCR : ∀ j ≤ J+1, |PowerSeries.coeff j (complexityShift H T)| ≤ E*(16*R₀)^j := by
    intro j hj
    refine (weighted_shift_coeff hE hHS hC j hj).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) j) hE.le
  have hCR' (k : ℕ) (hk : 1 ≤ k) (hkJ : k ≤ J+1) :
      |b - truncationValue (complexityShift H T) k (1/(g:ℝ))| ≤ E*(16*R₀/(g:ℝ))^k := by
    have hu : 0 ≤ A := by positivity
    have hOther : |b - truncationValue T k (1/((g-H:ℕ):ℝ))| ≤ E*(2*R₀/(g:ℝ))^k := by
      apply (hTR k hk hkJ).trans
      rw [hSum]
      apply mul_le_mul_of_nonneg_left _ hE.le
      apply pow_le_pow_left₀ (by positivity)
      apply (div_le_div_iff₀ hT0 hg0).mpr
      have ha := mul_le_mul_of_nonneg_right hA (show 0 ≤ w by positivity)
      simpa only [R₀] using (show A*w*(g:ℝ) ≤ (2*(2*(L:ℝ)*B*w))*((g-H:ℕ):ℝ) by
        have he : A*w ≤ R₀ := ha
        nlinarith only [mul_le_mul he hHalf hg0.le hR0])
    have hShift := inverse_scale_shift_error T g H R₀ E hg0 hHS
      (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith) hE.le k hk
      (fun j hj => hC j (by omega))
    rw [← hSub] at hShift
    refine ((abs_sub_le _ _ _).trans (add_le_add hOther hShift)).trans ?_
    have h₀ : (2*R₀/(g:ℝ))^k ≤ (8*R₀/(g:ℝ))^k :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hg0.le) _
    have h₁ : (2:ℝ) ≤ 2^k := by
      have hbase : (1:ℝ) ≤ 2 := by norm_num
      simpa only [pow_one] using pow_le_pow_right₀ hbase hk
    calc
      _ ≤ E*(8*R₀/(g:ℝ))^k + E*(8*R₀/(g:ℝ))^k :=
        add_le_add (mul_le_mul_of_nonneg_left h₀ hE.le) le_rfl
      _ = E*(2*(8*R₀/(g:ℝ))^k) := by ring
      _ ≤ E*(2^k*(8*R₀/(g:ℝ))^k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (by positivity)) hE.le
      _ = _ := by rw [← mul_pow]; congr 2; ring
  have hUsed := scalar_times_boundary_expansion u b F (complexityShift H T) g Rₛ (16*R₀)
    E hg0 (by positivity) (hSR₀.trans (by linarith)) hSw hE.le (J+1) (by omega) hTrue hCR hCR'
  have hFinal : 4*(16*R₀) ≤ R := by
    have hh := mul_le_mul_of_nonneg_right hBudget (show 0 ≤ w by positivity)
    convert hh using 1
    unfold R₀
    ring
  constructor
  · intro j hj
    exact (hUsed.1 j (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hFinal j) hE.le)
  · have he : (8*Real.pi^2)^δ*(g:ℝ)^δ*localShiftedRatio G n H z ℓ x g = b*u := by
      change (8*Real.pi^2)^δ*(g:ℝ)^δ * (wpVolume G (g-H) p y / cuspVolume G g n) = _
      unfold b u
      have he := div_mul_div_cancel₀ (a := wpVolume G (g-H) p y) (c := cuspVolume G g n)
        (cuspVolume_pos_large_genus G (g-H) p (by omega)).ne'
      rw [← he]
      ring
    rw [he]
    exact (hUsed.2 (J+1) (by omega) le_rfl).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hFinal hg0.le) _) hE.le)


private theorem inverse_expansion_coefficient_tendsto_at (f scale a : ℕ → ℝ)
    (hscale : Tendsto scale atTop atTop) (k : ℕ)
    (ha : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ i ≥ N,
      0 < scale i ∧ |f i-∑ j ∈ range (k+1), a j/(scale i)^j| ≤ C/(scale i)^(k+1)) :
    Tendsto (fun i => (scale i)^k *
      (f i - ∑ j ∈ range k, a j / (scale i)^j)) atTop (𝓝 (a k)) := by
  obtain ⟨C,hC,G,hG⟩ := ha
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Gs,hGs⟩ := eventually_atTop.mp (hscale.eventually (eventually_gt_atTop (C/ε)))
  refine ⟨max G Gs,?_⟩
  intro i hi
  have hgi : G ≤ i := (le_max_left _ _).trans hi
  have hgsi : Gs ≤ i := (le_max_right _ _).trans hi
  obtain ⟨hs,hb⟩ := hG i hgi
  have hid : (scale i)^k * (f i-∑j∈range k,a j/(scale i)^j)-a k =
      (scale i)^k * (f i-∑j∈range (k+1),a j/(scale i)^j) := by
    rw [sum_range_succ]
    field_simp [hs.ne']
    ring
  have hm : |(scale i)^k * (f i-∑j∈range k,a j/(scale i)^j)-a k| ≤ C/scale i := by
    rw [hid,abs_mul,abs_of_pos (pow_pos hs k)]
    calc
      _ ≤ (scale i)^k*(C/(scale i)^(k+1)) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg hs.le _)
      _ = C/scale i := by rw [pow_succ]; field_simp [hs.ne']
  rw [Real.dist_eq]
  apply hm.trans_lt
  apply (div_lt_iff₀ hs).mpr
  have hh := (div_lt_iff₀ hε).mp (hGs i hgsi)
  linarith

private theorem inverse_limit_coefficients_through (f scale a : ℕ → ℝ)
    (hscale : Tendsto scale atTop atTop) (J : ℕ)
    (ha : ∀ k ≤ J, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ i ≥ N,
      0 < scale i ∧ |f i-∑ j ∈ range (k+1), a j/(scale i)^j| ≤ C/(scale i)^(k+1)) :
    ∀ k ≤ J, inverseLimitCoefficient f scale k = a k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hK
    rw [inverseLimitCoefficient_eq]
    have hs (i : ℕ) :
        (∑j:Fin k,inverseLimitCoefficient f scale j/(scale i)^(j:ℕ)) =
          ∑j∈range k,a j/(scale i)^j := by
      calc
        _ = ∑j:Fin k,a j/(scale i)^(j:ℕ) := by
          apply sum_congr rfl
          intro j hj
          rw [ih j j.isLt (j.isLt.le.trans hK)]
        _ = _ := Fin.sum_univ_eq_sum_range (fun j : ℕ => a j/(scale i)^j) k
    simp_rw [hs]
    exact (inverse_expansion_coefficient_tendsto_at f scale a hscale k (ha k hK)).limUnder_eq

/-- The exact local shifted-volume statement follows from the sharp boundary
expansion alone. The coefficients are identified with its original recursive
inverse limits, with no alteration of the genus shift or scalar normalization. -/
theorem local_shifted_volume_classical_on_boundary_orders {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (orders : ℕ → Prop)
    (hBoundary : PhysicalBoundaryLinearExpansionOn G orders) :
    ∃ c : ℕ,2 ≤ c ∧ ∀(J H₀ δ n z ℓ : ℕ)(x : Fin ℓ→ℝ),
      1 ≤ δ → 1 ≤ z+ℓ → z+ℓ+δ=n+2*H₀ → (∀i,0 ≤ x i) →
      (∀ k ≤ J, orders (k+1)) →
      let L := J+H₀+δ+1
      (∀g:ℕ,(((c*L:ℕ):ℝ)^c*(n+1:ℝ) ≤ g) →
        |localShiftedRatio G n H₀ z ℓ x g-
          ((8*Real.pi^2)^δ*(g:ℝ)^δ)⁻¹*
            (∑j∈range (J+1),localShiftedCoefficient G n H₀ δ z ℓ x j/(g:ℝ)^j)| ≤
          (1/(g:ℝ)^(δ+J+1))*(n+1:ℝ)^(J+1)*
            (((c*L:ℕ):ℝ)^(c*(J+1)))*(1+∑i,x i)^(2*J+2)*Real.exp ((∑i,x i)/2)) ∧
      ∀j:ℕ,j ≤ J →
        |localShiftedCoefficient G n H₀ δ z ℓ x j| ≤
          (n+1:ℝ)^j*(((c*L:ℕ):ℝ)^(c*j))*(1+∑i,x i)^(2*j)*Real.exp ((∑i,x i)/2) := by
  obtain ⟨c, hc, h⟩ := shifted_volume_normalized_expansion_of_boundary G orders hBoundary
  refine ⟨c, hc, ?_⟩
  intro J H δ n z ℓ x hδ hp hDim hx hOrders
  obtain ⟨F, hF⟩ := h H δ n z ℓ x hδ hp hDim hx
  let σ (i : ℕ) : ℝ := ((i+H+3:ℕ):ℝ)
  let u (g : ℕ) : ℝ := (8*Real.pi^2)^δ*(g:ℝ)^δ*localShiftedRatio G n H z ℓ x g
  let E := Real.exp ((∑i,x i)/2)
  let W := (1+∑i,x i)^2
  have hE : 0 < E := by positivity
  have hσ : Tendsto σ atTop atTop := by
    have ht := (tendsto_add_atTop_nat H).comp (tendsto_add_atTop_nat 3)
    simpa only [σ, Function.comp_def, Nat.add_right_comm] using tendsto_natCast_atTop_atTop.comp ht
  have hExpansion : ∀ K ≤ J, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ i ≥ N,
      0 < σ i ∧ |u (i+H+3) - ∑ j ∈ range (K+1), PowerSeries.coeff j F/(σ i)^j| ≤
        C/(σ i)^(K+1) := by
    intro K hK
    let L := K+H+δ+1
    let r := ((c*L:ℕ):ℝ)^c*((n:ℝ)+1)
    let A := E*(r*W)^(K+1)
    obtain ⟨k₀,hk₀⟩ := exists_nat_gt r
    refine ⟨A+1, by unfold A; positivity, k₀, ?_⟩
    intro i hi
    let g := i+H+3
    have hgi : k₀ ≤ g := by unfold g; omega
    have hgr : r ≤ (g:ℝ) := hk₀.le.trans (by exact_mod_cast hgi)
    have hg0 : 0 < (g:ℝ) := by unfold g; positivity
    refine ⟨hg0, ?_⟩
    have he := (hF K g (hOrders K hK) hgr).2
    change |u g - truncationValue F (K+1) (1/(g:ℝ))| ≤ E*(r*W/(g:ℝ))^(K+1) at he
    change |u g - ∑ j ∈ range (K+1), PowerSeries.coeff j F/(g:ℝ)^j| ≤ _
    simp only [truncationValue, div_pow, one_pow, mul_one_div] at he
    apply he.trans
    change E*((r*W)^(K+1)/(g:ℝ)^(K+1)) ≤ (A+1)/(g:ℝ)^(K+1)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by unfold A; linarith) (by positivity)
  have hCoeff (j : ℕ) (hj : j ≤ J) :
      localShiftedCoefficient G n H δ z ℓ x j = PowerSeries.coeff j F :=
    inverse_limit_coefficients_through _ _ _ hσ J hExpansion j hj
  let L := J+H+δ+1
  let r := ((c*L:ℕ):ℝ)^c*((n:ℝ)+1)
  have hL : 1 ≤ L := by unfold L; omega
  refine ⟨?_, ?_⟩
  · intro g hg
    change r ≤ (g:ℝ) at hg
    have hg0 : 0 < (g:ℝ) := (show 0 < r by unfold r; positivity).trans_le hg
    let Q := (8*Real.pi^2)^δ*(g:ℝ)^δ
    have hQ : 0 < Q := by unfold Q; positivity
    let t := localShiftedRatio G n H z ℓ x g
    let S := ∑ j ∈ range (J+1), PowerSeries.coeff j F/(g:ℝ)^j
    have he := (hF J g (hOrders J le_rfl) hg).2
    change |Q*t - truncationValue F (J+1) (1/(g:ℝ))| ≤ E*(r*W/(g:ℝ))^(J+1) at he
    simp only [truncationValue, div_pow, one_pow, mul_one_div] at he
    have hSum : (∑ j ∈ range (J+1), localShiftedCoefficient G n H δ z ℓ x j/(g:ℝ)^j)=S := by
      apply sum_congr rfl
      intro j hj
      rw [hCoeff j (by have := mem_range.mp hj; omega)]
    rw [hSum]
    change |t-Q⁻¹*S| ≤ (1/(g:ℝ)^(δ+J+1))*((n:ℝ)+1)^(J+1)*
      ((c*L:ℕ):ℝ)^(c*(J+1))*(1+∑ i,x i)^(2*J+2)*E
    have heq : (Q*t-S)/Q = t-Q⁻¹*S := by
      rw [sub_div, mul_div_cancel_left₀ _ hQ.ne', div_eq_inv_mul]
    rw [← heq, abs_div, abs_of_pos hQ]
    apply (div_le_div_of_nonneg_right he hQ.le).trans
    have hPi : 1 ≤ (8*Real.pi^2)^δ := one_le_pow₀ (by nlinarith [Real.pi_gt_three])
    have hq : (g:ℝ)^δ ≤ Q := le_mul_of_one_le_left (by positivity) hPi
    refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hg0 _) hq).trans_eq ?_
    unfold r W
    rw [show δ+J+1=δ+(J+1) by omega, pow_add, show 2*J+2=2*(J+1) by omega,
      pow_mul, pow_mul]
    simp only [div_pow, mul_pow]
    field_simp [hg0.ne']
    ring
  · intro j hj
    obtain ⟨g,hg⟩ := exists_nat_gt r
    have he := (hF J g (hOrders J le_rfl) hg.le).1 j hj
    rw [hCoeff j hj]
    change |PowerSeries.coeff j F| ≤ ((n:ℝ)+1)^j*((c*L:ℕ):ℝ)^(c*j)*(1+∑i,x i)^(2*j)*E
    refine he.trans_eq ?_
    change E*(r*W)^j = _
    unfold r W
    simp only [mul_pow, pow_mul]
    ring

/-- The exact local shifted-volume statement follows from the sharp boundary
expansion alone. The coefficients are identified with its original recursive
inverse limits, with no alteration of the genus shift or scalar normalization. -/
theorem local_shifted_volume_classical_of_boundary_expansion {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (hBoundary : PhysicalBoundaryLinearExpansion G) :
    ∃ c : ℕ,2 ≤ c ∧ ∀(J H₀ δ n z ℓ : ℕ)(x : Fin ℓ→ℝ),
      1 ≤ δ → 1 ≤ z+ℓ → z+ℓ+δ=n+2*H₀ → (∀i,0 ≤ x i) →
      let L := J+H₀+δ+1
      (∀g:ℕ,(((c*L:ℕ):ℝ)^c*(n+1:ℝ) ≤ g) →
        |localShiftedRatio G n H₀ z ℓ x g-
          ((8*Real.pi^2)^δ*(g:ℝ)^δ)⁻¹*
            (∑j∈range (J+1),localShiftedCoefficient G n H₀ δ z ℓ x j/(g:ℝ)^j)| ≤
          (1/(g:ℝ)^(δ+J+1))*(n+1:ℝ)^(J+1)*
            (((c*L:ℕ):ℝ)^(c*(J+1)))*(1+∑i,x i)^(2*J+2)*Real.exp ((∑i,x i)/2)) ∧
      ∀j:ℕ,j ≤ J →
        |localShiftedCoefficient G n H₀ δ z ℓ x j| ≤
          (n+1:ℝ)^j*(((c*L:ℕ):ℝ)^(c*j))*(1+∑i,x i)^(2*j)*Real.exp ((∑i,x i)/2) := by
  have hall : PhysicalBoundaryLinearExpansionOn G (fun _ => True) := by
    obtain ⟨c,hc,h⟩ := hBoundary
    refine ⟨c,hc,?_⟩
    intro p hp x hx
    obtain ⟨T,hT⟩ := h p hp x hx
    exact ⟨T,fun J g hJ _ => hT J g hJ⟩
  obtain ⟨c,hc,h⟩ := local_shifted_volume_classical_on_boundary_orders G (fun _ => True) hall
  exact ⟨c,hc,fun J H δ n z ℓ x hδ hp he hx => h J H δ n z ℓ x hδ hp he hx (fun _ _ => trivial)⟩

end WP.V5.Spectral.LeadingPantsVolumeProof
