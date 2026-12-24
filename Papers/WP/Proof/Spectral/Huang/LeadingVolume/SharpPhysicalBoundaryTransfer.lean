import Papers.WP.Proof.Spectral.Huang.LeadingVolume.BoundaryProfileExpansion
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.LocalShiftedVolumeAssembly

/-! The sharp normalized intersection estimate implies the sharp physical
boundary estimate. The infinite degree sum preserves the original
exponential length factor and the linear marking loss per order. -/

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.HigherOrder PowerSeries Finset

def sharpProfileScale (b J p : ℕ) : ℝ := ((b*(J+1):ℕ):ℝ)^b*((p:ℝ)+1)

/-- The numerical content of the sharp normalized intersection estimate,
expressed in inverse genus at the physical parameter zero. -/
def SharpNumericalProfileExpansion (P : PsiTheory) : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧ ∀ p : ℕ, 1 ≤ p → ∃ a : (Fin p → ℕ) → ℕ → ℝ,
    (∀ d, a d 0 = 1) ∧ ∀ J : ℕ, 1 ≤ J →
      (∀ d j, j ≤ J → |a d j| ≤ sharpProfileScale b J p^j * (1+∑ i,(d i:ℝ))^(2*j)) ∧
      ∀ g : ℕ, sharpProfileScale b J p ≤ (g:ℝ) → ∀ k : ℕ, 1 ≤ k → k ≤ J → ∀ d,
        |profile P g (List.ofFn d) 0 - ∑ j ∈ range k, a d j/(g:ℝ)^j| ≤
          (sharpProfileScale b J p/(g:ℝ))^k * (1+∑ i,(d i:ℝ))^(2*k)

private theorem boundary_moment_budget (b : ℕ) (hb : 2 ≤ b) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ J p : ℕ,
      sharpProfileScale b J p ≤ sharpProfileScale c J p ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ J →
        sharpProfileScale b J p^j * (Real.exp 2 * ((2*j).factorial:ℝ)) ≤
          sharpProfileScale c J p^j := by
  let c := b+3+⌈4*Real.exp 2⌉₊
  have hc : 2 ≤ c := by unfold c; omega
  have hbc : b ≤ c := by unfold c; omega
  have hbcc : b+2 ≤ c := by unfold c; omega
  have hExp : 4*Real.exp 2 ≤ (c:ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (show ⌈4*Real.exp 2⌉₊ ≤ c by unfold c; omega))
  refine ⟨c,hc,?_⟩
  intro J p
  let v : ℝ := (J:ℝ)+1
  let x := (b:ℝ)*v
  let y := (c:ℝ)*v
  have hv : 1 ≤ v := le_add_of_nonneg_left (Nat.cast_nonneg J)
  have hX : 1 ≤ x := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ b by omega)) hv
  have hY : 1 ≤ y := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ c by omega)) hv
  have hy : 4*Real.exp 2*v^2 ≤ y^2 := by
    have hc' : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    have hcs : (c:ℝ) ≤ (c:ℝ)^2 := by nlinarith
    unfold y
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hExp.trans hcs) (sq_nonneg v)
  have hx : x ≤ y := mul_le_mul_of_nonneg_right (by exact_mod_cast hbc) (by linarith)
  have hS : sharpProfileScale b J p = x^b*((p:ℝ)+1) := by
    unfold sharpProfileScale x v
    push_cast
    rfl
  have hT : sharpProfileScale c J p = y^c*((p:ℝ)+1) := by
    unfold sharpProfileScale y v
    push_cast
    rfl
  have hBase : x^b ≤ y^b := pow_le_pow_left₀ (by linarith) hx _
  constructor
  · rw [hS,hT]
    exact mul_le_mul_of_nonneg_right (hBase.trans (pow_le_pow_right₀ hY hbc)) (by positivity)
  · intro j hj hjJ
    have hE1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hFact0 : (((2*j).factorial:ℕ):ℝ) ≤ ((2:ℝ)*j)^(2*j) := by
      exact_mod_cast Nat.factorial_le_pow (2*j)
    have hFact : ((2*j).factorial:ℝ) ≤ ((2*v)^2)^j := by
      rw [← pow_mul]
      refine hFact0.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have h : (j:ℝ) ≤ J := by exact_mod_cast hjJ
      unfold v
      linarith
    have hMoment : Real.exp 2 * ((2*j).factorial:ℝ) ≤ (4*Real.exp 2*v^2)^j := by
      calc
        _ ≤ Real.exp 2^j * ((2*v)^2)^j := mul_le_mul
          (by simpa using pow_le_pow_right₀ hE1 hj) hFact (by positivity) (by positivity)
        _ = _ := by rw [← mul_pow]; congr 1; ring
    have hSize : sharpProfileScale b J p * (4*Real.exp 2*v^2) ≤ sharpProfileScale c J p := by
      rw [hS,hT]
      calc
        _ = (x^b * (4*Real.exp 2*v^2))*((p:ℝ)+1) := by ring
        _ ≤ (y^b*y^2)*((p:ℝ)+1) := mul_le_mul_of_nonneg_right
          (mul_le_mul hBase hy (by positivity) (pow_nonneg (by linarith) _)) (by positivity)
        _ = y^(b+2)*((p:ℝ)+1) := by rw [pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY hbcc) (by positivity)
    calc
      _ ≤ sharpProfileScale b J p^j * (4*Real.exp 2*v^2)^j :=
        mul_le_mul_of_nonneg_left hMoment (by unfold sharpProfileScale; positivity)
      _ = (sharpProfileScale b J p * (4*Real.exp 2*v^2))^j := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (by unfold sharpProfileScale; positivity) hSize _

/-- Transfer the actual normalized profiles to the actual physical volume
with the full threshold and coefficient bounds used in the frozen ratio. -/
theorem physical_boundary_expansion_of_sharp_profiles {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (hSharp : SharpNumericalProfileExpansion P) :
    PhysicalBoundaryLinearExpansion G := by
  obtain ⟨b, hb, hProfiles⟩ := hSharp
  obtain ⟨c, hc, hBudget⟩ := boundary_moment_budget b hb
  refine ⟨c,hc,?_⟩
  intro p hp L hL
  obtain ⟨a, a0, ha⟩ := hProfiles p hp
  let T : Series := PowerSeries.mk fun j => ∑' d : Fin p → ℕ, a d j * boundaryDegreeWeight p L d
  refine ⟨T,?_⟩
  intro J g hJ
  change sharpProfileScale c J p ≤ (g:ℝ) → _
  intro hg
  let X : ℝ := 1+∑ i,L i
  let E := Real.exp ((∑ i,L i)/2)
  let B := sharpProfileScale b J p
  let A := sharpProfileScale c J p
  have hX : 0 ≤ X := by
    have h := sum_nonneg (s := (univ : Finset (Fin p))) (fun i _ => hL i)
    unfold X
    linarith
  have hE : 0 < E := Real.exp_pos _
  have hB : 0 ≤ B := by unfold B sharpProfileScale; positivity
  have hA : 0 ≤ A := by unfold A sharpProfileScale; positivity
  have hGenus : 2 ≤ g := by
    have hc2 : (2:ℝ) ≤ c := by exact_mod_cast hc
    have hc1 : (1:ℝ) ≤ c := by linarith
    have hbase : (c:ℝ) ≤ ((c*(J+1):ℕ):ℝ) := by
      push_cast
      exact le_mul_of_one_le_right (zero_le_one.trans hc1)
        (le_add_of_nonneg_left (Nat.cast_nonneg J))
    have hpw : (((c*(J+1):ℕ):ℝ)) ≤ (((c*(J+1):ℕ):ℝ))^c := by
      simpa using pow_le_pow_right₀ (hc1.trans hbase) (show 1 ≤ c by omega)
    have hwind : (2:ℝ) ≤ A := (hc2.trans (hbase.trans hpw)).trans (by
      unfold A sharpProfileScale
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg p)))
    exact_mod_cast hwind.trans hg
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hStable : Stable g p := by unfold Stable; omega
  have hDegree (j : ℕ) (hj : j ≤ J) := boundaryDegreeWeight_tsum_abs_polynomial_le p (2*j) L hL
    (fun d => a d j) (B^j) (pow_nonneg hB _) (fun d => (ha J hJ).1 d j hj)
  have hMoment (j : ℕ) (hj : 1 ≤ j) (hjJ : j ≤ J) :
      B^j * (Real.exp 2 * ((2*j).factorial:ℝ)) * X^(2*j) * E ≤ E*(A*X^2)^j := by
    have hh := (hBudget J p).2 j hj hjJ
    calc
      _ ≤ A^j * X^(2*j) * E := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh (pow_nonneg hX _)) hE.le
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  have hExact (j : ℕ) : PowerSeries.coeff j T = ∑' d : Fin p → ℕ,
      a d j * boundaryDegreeWeight p L d := PowerSeries.coeff_mk _ _
  constructor
  · intro j hj
    rw [hExact]
    by_cases h0 : j=0
    · subst j
      simp only [a0, one_mul, pow_zero, mul_one]
      rw [boundaryDegreeWeight_tsum, abs_of_nonneg (prod_nonneg fun i _ =>
        zero_le_one.trans (one_le_boundaryFactor 0 (L i)))]
      exact boundaryFactor_zero_product_le_exp p L hL
    · have hbound := (hDegree j hj).2
      change _ ≤ B^j * (Real.exp 2 * ((2*j).factorial:ℝ) * X^(2*j) * E) at hbound
      change _ ≤ E*(A*X^2)^j
      exact hbound.trans (by convert hMoment j (by omega) hj using 1; ring)
  · intro k hk hkJ
    let f (d : Fin p → ℕ) := profile P g (List.ofFn d) 0 - ∑ j ∈ range k, a d j/(g:ℝ)^j
    have hWin : B ≤ (g:ℝ) := (hBudget J p).1.trans hg
    have hNumerical (d : Fin p → ℕ) : |f d| ≤ (B/(g:ℝ))^k*(1+∑ i,(d i:ℝ))^(2*k) :=
      (ha J hJ).2 g hWin k hk hkJ d
    obtain ⟨hs, ht⟩ := boundaryDegreeWeight_tsum_abs_polynomial_le p (2*k) L hL f
      ((B/(g:ℝ))^k) (by positivity) hNumerical
    have hsumm (j : ℕ) (hj : j ∈ range k) : Summable fun d : Fin p → ℕ =>
        (a d j/(g:ℝ)^j)*boundaryDegreeWeight p L d := by
      have hh := (hDegree j (by have := mem_range.mp hj; omega)).1.div_const ((g:ℝ)^j)
      exact hh.congr (by intro d; ring)
    have hSum := summable_sum (s := range k) fun j hj => hsumm j hj
    have he (d : Fin p → ℕ) : f d * boundaryDegreeWeight p L d =
        profile P g (List.ofFn d) 0 * boundaryDegreeWeight p L d -
          ∑ j ∈ range k, (a d j/(g:ℝ)^j) * boundaryDegreeWeight p L d := by
      unfold f
      rw [sub_mul, sum_mul]
    have hProf := (hs.add hSum).congr (fun d => by rw [he, sub_add_cancel])
    have hVolume : (∑' d : Fin p → ℕ, f d * boundaryDegreeWeight p L d) =
        wpVolume G g p L / cuspVolume G g p - truncationValue T k (1/(g:ℝ)) := by
      simp_rw [he]
      rw [hProf.tsum_sub hSum, Summable.tsum_finsetSum hsumm,
        ← boundaryVolumeModel_div_eq_profile_tsum,
        Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hStable hL,
        Geometry.cuspVolume_eq_volumeModel P G _ _ hStable, truncationValue_at_inverse]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [hExact, ← tsum_div_const]
      apply tsum_congr
      intro d
      ring
    rw [hVolume] at ht
    refine ht.trans ?_
    change (B/(g:ℝ))^k * (Real.exp 2 * ((2*k).factorial:ℝ) * X^(2*k) * E) ≤
      E*(A*X^2/(g:ℝ))^k
    calc
      _ = (B^k * (Real.exp 2 * ((2*k).factorial:ℝ)) * X^(2*k) * E)/(g:ℝ)^k := by
        rw [div_pow]
        ring
      _ ≤ (E*(A*X^2)^k)/(g:ℝ)^k :=
        div_le_div_of_nonneg_right (hMoment k hk hkJ) (pow_nonneg hg0.le k)
      _ = _ := by rw [div_pow]; ring

end WP.V5.Spectral.LeadingPantsVolumeProof
