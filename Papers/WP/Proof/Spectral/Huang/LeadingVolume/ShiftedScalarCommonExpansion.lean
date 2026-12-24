import Papers.WP.Proof.Spectral.Huang.LeadingVolume.ClosedHandleCommonScale
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.FiniteUnitProductRemainder
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.UniformScalarFirstRemainder

/-! The entire actual shifted scalar volume ratio at every finite order.
The normalized inverse scale is linear in the original cusp count. -/

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.HigherOrder PowerSeries Finset

private lemma complexity_real_formula (g p : ℕ) (hg : 2 ≤ g) :
    (complexity g p : ℝ) = 2 * (g : ℝ) + p - 2 := by
  unfold complexity
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

private theorem actual_handle_ratio_product {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n H : ℕ) (hg : H+2 ≤ g) :
    (∏ i ∈ range H, cuspVolume G (g-(i+1)) (n+2*(i+1)) /
        cuspVolume G (g-i) (n+2*i)) = cuspVolume G (g-H) (n+2*H) / cuspVolume G g n := by
  induction H with
  | zero => simp [(cuspVolume_pos_large_genus G g n (by omega)).ne']
  | succ H ih =>
    rw [prod_range_succ, ih (by omega), mul_comm, div_mul_div_cancel₀
      (cuspVolume_pos_large_genus G (g-H) (n+2*H) (by omega)).ne']

private theorem actual_cusp_ratio_product {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g p δ : ℕ) (r : ℝ) (hg : 2 ≤ g) :
    (∏ i ∈ range δ, r * cuspVolume G g (p+i) / cuspVolume G g (p+(i+1))) =
      r^δ * cuspVolume G g p / cuspVolume G g (p+δ) := by
  induction δ with
  | zero => simp [(cuspVolume_pos_large_genus G g p hg).ne']
  | succ δ ih =>
    rw [prod_range_succ, ih, pow_succ]
    field_simp [(cuspVolume_pos_large_genus G g (p+δ) hg).ne',
      (cuspVolume_pos_large_genus G g (p+(δ+1)) hg).ne']

private theorem ScalarFiniteExpansionAt.mono_radius {u h R S : ℝ} {F : Series} {J : ℕ}
    (hR : 0 ≤ R) (hRS : R ≤ S) (hh : 0 < h) (hb : ScalarFiniteExpansionAt u F h R J) :
    ScalarFiniteExpansionAt u F h S J := by
  refine ⟨fun j hj => (hb.1 j hj).trans (pow_le_pow_left₀ hR hRS _), ?_⟩
  intro k hk hkJ
  exact (hb.2 k hk hkJ).trans (pow_le_pow_left₀ (div_nonneg hR hh.le)
    (div_le_div_of_nonneg_right hRS hh.le) _)

/-- The exact ordered scalar factors, before normalizing their common
inverse-genus scale. -/
def physicalShiftedScalarCommonGenusSeries (P : PsiTheory) (n H p δ : ℕ) : Series :=
  let s := n+2*H+2
  let m := H+δ+δ
  let cH (i : Fin H) : ℝ := if n+2*i.val=0 then 1/(s:ℝ) else (2-(n:ℝ))/(s:ℝ)
  let cB (i : Fin δ) : ℝ := (2*(H:ℝ)+2-((p+i.val:ℕ):ℝ))/(s:ℝ)
  let F₁ (i : Fin H) : Series :=
    if n+2*i.val=0 then
      complexityShift (cH i) (physicalScalarFactorSeries s (physicalClosedHandleSeries P))
    else complexityShift (cH i) (physicalScalarFactorSeries s (formalGenus P 0 (n+2*i.val)))
  let F₂ (i : Fin δ) : Series :=
    complexityShift (cB i) (physicalScalarFactorSeries s (formalCusp P 0 (p+i.val)))
  let F₃ (i : Fin δ) : Series := (1-PowerSeries.C (cB i)*PowerSeries.X)⁻¹
  let f := Fin.append (Fin.append F₁ F₂) F₃
  let fNat (i : ℕ) : Series := if hi : i < m then f ⟨i, hi⟩ else 1
  ∏ i ∈ range m, fNat i

theorem actual_shifted_scalar_common_genus_series_expansion {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ D : ℝ, 4 ≤ D ∧ ∀ n H p δ : ℕ, 1 ≤ p → p+δ = n+2*H →
      let s := n+2*H+2
      ∀ J g : ℕ, 1 ≤ J →
        D*((H:ℝ)+2*δ+1)*((J:ℝ)+1) ≤ (2*(g:ℝ))/s →
        ScalarFiniteExpansionAt
          ((8*Real.pi^2)^δ*(g:ℝ)^δ * (cuspVolume G (g-H) p / cuspVolume G g n))
          (physicalShiftedScalarCommonGenusSeries P n H p δ) ((2*(g:ℝ))/s) (D*((H:ℝ)+2*δ+1)*((J:ℝ)+1)) J := by
  obtain ⟨Da, hDa, hMarked⟩ := actual_marked_scalar_factors_common_scale G
  obtain ⟨Db, K, hDb, hClosed⟩ := actual_closed_handle_factor_common_scale G
  let A := Da + Db + 4
  let D := 3*A + (K:ℝ) + 4
  have hA : 4 ≤ A := by unfold A; linarith
  have hD : 4 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) K]
  refine ⟨D, hD, ?_⟩
  intro n H p δ hp hDim
  let s := n+2*H+2
  let m := H+δ+δ
  let cH (i : Fin H) : ℝ := if n+2*i.val=0 then 1/(s:ℝ) else (2-(n:ℝ))/(s:ℝ)
  let cB (i : Fin δ) : ℝ := (2*(H:ℝ)+2-((p+i.val:ℕ):ℝ))/(s:ℝ)
  let F₁ (i : Fin H) : Series :=
    if n+2*i.val=0 then
      complexityShift (cH i) (physicalScalarFactorSeries s (physicalClosedHandleSeries P))
    else complexityShift (cH i) (physicalScalarFactorSeries s (formalGenus P 0 (n+2*i.val)))
  let F₂ (i : Fin δ) : Series :=
    complexityShift (cB i) (physicalScalarFactorSeries s (formalCusp P 0 (p+i.val)))
  let F₃ (i : Fin δ) : Series := (1-PowerSeries.C (cB i)*PowerSeries.X)⁻¹
  let f := Fin.append (Fin.append F₁ F₂) F₃
  let fNat (i : ℕ) : Series := if hi : i < m then f ⟨i, hi⟩ else 1
  dsimp only
  intro J g hJ hg
  let h : ℝ := 2*(g:ℝ)/(s:ℝ)
  let R := A*((J:ℝ)+1)
  let W := D*((H:ℝ)+2*δ+1)*((J:ℝ)+1)
  change W ≤ h at hg
  have hs : 1 ≤ s := by unfold s; omega
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hR0 : 0 ≤ R := by unfold R; positivity
  have hm : (m:ℝ) = (H:ℝ)+2*δ := by unfold m; push_cast; ring
  have hcount : (1+2*(m:ℝ))*R ≤ W := by
    have hm0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
    have h : (1+2*(m:ℝ))*A ≤ D*((m:ℝ)+1) := by
      unfold D
      nlinarith only [hA, hm0, mul_nonneg (show 0 ≤ A by linarith) hm0,
        Nat.cast_nonneg (α := ℝ) K, mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hm0]
    change (1+2*(m:ℝ))*R ≤ W
    unfold R W
    rw [← hm]
    convert mul_le_mul_of_nonneg_right h (show 0 ≤ (J:ℝ)+1 by positivity) using 1
    ring
  have hWide : (K:ℝ)+3 ≤ h := by
    have hM : (1:ℝ) ≤ (m:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hJ1 : (1:ℝ) ≤ (J:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) J]
    have hD' : (K:ℝ)+3 ≤ D := by unfold D; linarith
    apply hD'.trans
    have hD0 : 0 ≤ D := by linarith
    have he : D ≤ D*((m:ℝ)+1)*((J:ℝ)+1) := by
      exact (le_mul_of_one_le_right hD0 hM).trans
        (le_mul_of_one_le_right (by positivity) hJ1)
    rw [hm] at he
    exact he.trans hg
  have hh : 0 < h := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hgLarge : H+K+2 ≤ g := by
    have hs' : 2*((H:ℝ)+1) ≤ s := by unfold s; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hg' : ((K:ℝ)+3)*(s:ℝ) ≤ 2*(g:ℝ) := (le_div_iff₀ hs0).mp hWide
    have he := (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ (K:ℝ)+3)).trans hg'
    have hf := mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (Nat.cast_nonneg (α := ℝ) H)
    exact_mod_cast (show (H:ℝ)+K+2 ≤ (g:ℝ) by nlinarith only [he,hf,Nat.cast_nonneg (α := ℝ) H])
  have hRWin : R ≤ h := by
    have ha : R ≤ (1+2*(m:ℝ))*R := le_mul_of_one_le_left hR0
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact ha.trans (hcount.trans hg)
  let u₁ (i : Fin H) := cuspVolume G (g-(i.val+1)) (n+2*(i.val+1)) /
    cuspVolume G (g-i.val) (n+2*i.val)
  let u₂ (i : Fin δ) := 4*Real.pi^2*(complexity (g-H) (p+i.val):ℝ) *
    cuspVolume G (g-H) (p+i.val)/cuspVolume G (g-H) (p+(i.val+1))
  let u₃ (i : Fin δ) := 1/(1-cB i/h)
  let u := Fin.append (Fin.append u₁ u₂) u₃
  let uNat (i : ℕ) : ℝ := if hi : i < m then u ⟨i,hi⟩ else 1
  have cBAbs (i : Fin δ) : |cB i| ≤ 1 := by
    have hi : p+i.val ≤ n+2*H := by have := i.isLt; omega
    have hi' : ((p+i.val:ℕ):ℝ) ≤ ((n+2*H:ℕ):ℝ) := by exact_mod_cast hi
    push_cast at hi'
    unfold cB
    rw [abs_div, abs_of_pos hs0, div_le_one hs0]
    apply abs_le.mpr
    unfold s
    push_cast
    constructor <;>
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) H,
        Nat.cast_nonneg (α := ℝ) (p+i.val)]
  have hBScale (i : Fin δ) : h-cB i = (complexity (g-H) (p+i.val):ℝ)/(s:ℝ) := by
    rw [complexity_real_formula _ _ (by omega), Nat.cast_sub (by omega : H ≤ g)]
    unfold h cB
    ring
  have h₁ (i : Fin H) : ScalarFiniteExpansionAt (u₁ i) (F₁ i) h R J := by
    have hi := i.isLt
    by_cases hn : n+2*i.val=0
    · have hn0 : n=0 := by omega
      have hi0 : i.val=0 := by omega
      have hc : |cH i| ≤ 1 := by
        unfold cH
        rw [ite_eq_left hn, abs_of_pos (by positivity), div_le_one hs0]
        exact_mod_cast hs
      have he : h-cH i = (complexity g 1:ℝ)/(s:ℝ) := by
        unfold cH h
        rw [ite_eq_left hn, complexity_real_formula _ _ (by omega)]
        push_cast
        ring
      have hWindow : Db*((J:ℝ)+1) ≤ h :=
        (mul_le_mul_of_nonneg_right (show Db ≤ A by unfold A; linarith) (by positivity)).trans hRWin
      have hz := hClosed s g hs (by omega) h (cH i) hc he J hJ hWindow
      have hr : Db*((J:ℝ)+1) ≤ R :=
        mul_le_mul_of_nonneg_right (show Db ≤ A by unfold A; linarith) (by positivity)
      simpa [F₁, hn, u₁, hn0, hi0] using hz.mono_radius (by positivity) hr hh
    · have hp' : 1 ≤ n+2*i.val := by omega
      have hps : n+2*i.val ≤ s := by unfold s; omega
      have hc : |cH i| ≤ 1 := by
        unfold cH
        rw [ite_eq_right hn, abs_div, abs_of_pos hs0, div_le_one hs0]
        apply abs_le.mpr
        unfold s
        push_cast
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) H]
      have he : h-cH i = (complexity (g-i.val) (n+2*i.val):ℝ)/(s:ℝ) := by
        unfold cH h
        rw [ite_eq_right hn, complexity_real_formula _ _ (by omega), Nat.cast_sub (by omega : i.val ≤ g)]
        push_cast
        ring
      have hr : Da*((J:ℝ)+1) ≤ R :=
        mul_le_mul_of_nonneg_right (show Da ≤ A by unfold A; linarith) (by positivity)
      have hz := (hMarked s (n+2*i.val) (g-i.val) hp' hps (by omega) h (cH i)
        hc he J hJ (hr.trans hRWin)).2
      have hgEq : g-i.val-1=g-(i.val+1) := by omega
      have hpEq : n+2*i.val+2=n+2*(i.val+1) := by omega
      unfold F₁
      rw [ite_eq_right hn]
      simpa only [u₁, hgEq, hpEq] using hz.mono_radius (by positivity) hr hh
  have h₂ (i : Fin δ) : ScalarFiniteExpansionAt (u₂ i) (F₂ i) h R J := by
    have hi := i.isLt
    have hps : p+i.val ≤ s := by unfold s; omega
    have hr : Da*((J:ℝ)+1) ≤ R :=
      mul_le_mul_of_nonneg_right (show Da ≤ A by unfold A; linarith) (by positivity)
    have hb := (hMarked s (p+i.val) (g-H) (by omega) hps (by omega) h (cB i) (cBAbs i)
      (hBScale i) J hJ (hr.trans hRWin)).1
    exact hb.mono_radius (by positivity) hr hh
  have h₃ (i : Fin δ) : ScalarFiniteExpansionAt (u₃ i) (F₃ i) h R J := by
    have hR4 : 4 ≤ R := hA.trans (le_mul_of_one_le_right (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) J]))
    constructor
    · intro j _
      unfold F₃
      rw [← pow_one ((1-PowerSeries.C (cB i)*PowerSeries.X : Series)⁻¹),
        inverse_linear_pow_coeff _ 1 j (by omega)]
      simp only [show 1+j-1=j by omega, Nat.choose_self, Nat.cast_one, one_mul, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((cBAbs i).trans (by linarith)) _
    · intro k hk _
      exact (physical_affine_unit_truncation h (cB i) (by linarith [hRWin]) (cBAbs i) k hk).trans
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hR4 hh.le) _)
  have hAll (i : Fin m) : ScalarFiniteExpansionAt (u i) (f i) h R J := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simpa only [u,f,Fin.append_left] using h₁ k
      · simpa only [u,f,Fin.append_left,Fin.append_right] using h₂ k
    · simpa only [u,f,Fin.append_right] using h₃ j
  have hSmall : (1+2*(m:ℝ))*(R*(1/h)) ≤ 1 := by
    rw [mul_one_div, ← mul_div_assoc, div_le_one hh]
    exact hcount.trans hg
  have hProduct := finite_product_remainder uNat fNat R (1/h) hR0 (by positivity)
    m J hSmall (fun i hi => by simpa [fNat, hi] using (hAll ⟨i,hi⟩).1)
    (fun i hi => by simpa only [fNat,uNat,dif_pos hi,mul_one_div] using (hAll ⟨i,hi⟩).2)
  have uProd : (∏ i ∈ range m, uNat i) =
      (8*Real.pi^2)^δ*(g:ℝ)^δ * (cuspVolume G (g-H) p / cuspVolume G g n) := by
    rw [← show (∏ i : Fin m, u i) = ∏ i ∈ range m, uNat i by
      rw [Finset.prod_fin_eq_prod_range]]
    unfold m u
    rw [Fin.prod_univ_add, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, mul_assoc]
    rw [← Finset.prod_mul_distrib]
    have hCombine (i : Fin δ) : u₂ i*u₃ i =
        (8*Real.pi^2*(g:ℝ))*cuspVolume G (g-H) (p+i.val)/cuspVolume G (g-H) (p+(i.val+1)) := by
      have hg0 : (g:ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
      have hh0 : h ≠ 0 := hh.ne'
      have hc := hBScale i
      have hc0 : (complexity (g-H) (p+i.val):ℝ) ≠ 0 := by
        exact_mod_cast (show complexity (g-H) (p+i.val) ≠ 0 by unfold complexity; omega)
      have hs' : (s:ℝ) ≠ 0 := hs0.ne'
      have hu : 1-cB i/h = (complexity (g-H) (p+i.val):ℝ)/(2*(g:ℝ)) := by
        have hn : 1 - cB i/h = (h-cB i)/h := by
          rw [sub_div, div_self hh0]
        rw [hn, hc]
        unfold h
        field_simp [hg0, hs']
      unfold u₂ u₃
      rw [hu]
      field_simp [hc0, hg0]
      ring
    simp_rw [hCombine]
    have ha : (∏ i, u₁ i) = cuspVolume G (g-H) (n+2*H) / cuspVolume G g n := by
      unfold u₁
      rw [Fin.prod_univ_eq_prod_range (fun i : ℕ =>
        cuspVolume G (g-(i+1)) (n+2*(i+1)) / cuspVolume G (g-i) (n+2*i)) H]
      exact actual_handle_ratio_product G g n H (by omega)
    have hb := actual_cusp_ratio_product G (g-H) p δ (8*Real.pi^2*(g:ℝ)) (by omega)
    rw [ha, Fin.prod_univ_eq_prod_range (fun i : ℕ =>
      (8*Real.pi^2*(g:ℝ))*cuspVolume G (g-H) (p+i)/cuspVolume G (g-H) (p+(i+1))) δ,
      hb, hDim, mul_pow]
    field_simp [(cuspVolume_pos_large_genus G (g-H) (n+2*H) (by omega)).ne',
      (cuspVolume_pos_large_genus G g n (by omega)).ne']
  refine ⟨?_, ?_⟩
  · intro j hj
    exact (hProduct.1 j hj).trans (pow_le_pow_left₀ (by positivity) hcount _)
  · intro k hk hkJ
    rw [← uProd]
    refine (hProduct.2 k hk hkJ).trans ?_
    rw [mul_one_div, ← mul_div_assoc]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hcount hh.le) _

theorem actual_shifted_scalar_expansions_common_genus {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ D : ℝ, 4 ≤ D ∧ ∀ n H p δ : ℕ, 1 ≤ p → p+δ = n+2*H →
      let s := n+2*H+2
      ∃ F : Series, ∀ J g : ℕ, 1 ≤ J →
        D*((H:ℝ)+2*δ+1)*((J:ℝ)+1) ≤ (2*(g:ℝ))/s →
        ScalarFiniteExpansionAt
          ((8*Real.pi^2)^δ*(g:ℝ)^δ * (cuspVolume G (g-H) p / cuspVolume G g n))
          F ((2*(g:ℝ))/s) (D*((H:ℝ)+2*δ+1)*((J:ℝ)+1)) J := by
  obtain ⟨D,hD,h⟩ := actual_shifted_scalar_common_genus_series_expansion G
  refine ⟨D,hD,?_⟩
  intro n H p δ hp hDim
  exact ⟨physicalShiftedScalarCommonGenusSeries P n H p δ,h n H p δ hp hDim⟩

end WP.V5.Spectral.LeadingPantsVolumeProof
