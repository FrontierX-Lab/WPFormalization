import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningLength
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.Mean
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCoefficientBase

/-! The cap-size estimate of Q.2 on the original Weil–Petersson law.
The counted waists have the common physical length cutoff, and their
planar cusp allocations are compared with the real saddle-dependent cutoff.

Checkpoint reconstruction. Public types and definition values were compared
with the original Lean artifact. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.EndpointCuts

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.EndpointWaists WP.V5.Stage1.SinglePlanar WP.V5.Stage1.SupercriticalPlanarScore
open scoped BigOperators ENNReal Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)

def qOversizedCapCount {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (K δ : ℝ) : ℕ :=
  ∑ k ∈ qLongWaistTypes n K, H.planarCount X k δ

/-- At least one genuine short planar waist encloses more than K cusp labels. -/
def qOversizedCapEvent (g n : ℕ) (K δ : ℝ) : Set (G.Moduli g n (fun _ => 0)) :=
  {X | 0 < qOversizedCapCount H X K δ}

theorem mem_qOversizedCapEvent_iff {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (K δ : ℝ) :
    X ∈ qOversizedCapEvent H g n K δ ↔
      ∃ γ : H.Primitive g n X, H.length γ ≤ δ ∧
        ∃ S : Finset (Fin n), H.planarSide γ = some S ∧ K < (S.card : ℝ) := by
  change 0 < qOversizedCapCount H X K δ ↔ _
  rw [qOversizedCapCount, Finset.sum_pos_iff]
  constructor
  · rintro ⟨k, hk, hpos⟩
    obtain ⟨γ, hγ, S, hS, rfl⟩ := (generalPlanar_count_pos_iff H X k δ).mp hpos
    exact ⟨γ, hγ, S, hS, (Finset.mem_filter.mp hk).2⟩
  · rintro ⟨γ, hγ, S, hS, hK⟩
    have hmax : S.card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ S
    exact ⟨S.card, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨H.planar_stable γ S hS, hmax⟩, hK⟩,
      (generalPlanar_count_pos_iff H X S.card δ).mpr ⟨γ, hγ, S, hS, rfl⟩⟩

theorem qOversizedCapEvent_measurable (g n : ℕ) (K δ : ℝ) :
    MeasurableSet (qOversizedCapEvent H g n K δ) := by
  apply measurableSet_lt measurable_const
  exact Finset.measurable_sum _ (fun k _ => H.measurable_planarCount g n k δ)

private theorem qCap_weight_bound (P : PsiTheory) {x K : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) xCritical) (hK0 : 0 ≤ K) {k : ℕ}
    (hk : 2 ≤ k) (hK : K < (k : ℝ)) :
    generalPlanarTypeWeight P k x ≤
      Real.exp (2 - (1 - x / xCritical) * K / 2) *
        generalPlanarTypeWeight P k xCritical := by
  let e := 1 - x / xCritical
  have hxc := Analysis.xCritical_pos_parameter
  have he : 0 < e := sub_pos.mpr ((div_lt_one hxc).mpr hx.2)
  have he1 : e ≤ 1 := sub_le_self _ (div_nonneg hx.1.le hxc.le)
  have hx' : x ≤ xCritical * Real.exp (-e) := by
    have h := Real.one_sub_le_exp_neg e
    have hx'' : x / xCritical = 1 - e := by dsimp [e]; ring
    rw [← hx''] at h
    exact (div_le_iff₀ hxc).mp h |>.trans_eq (mul_comm _ _)
  have hcoef : 0 ≤ 2 * primitivePlanarWeight P k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm]
    exact mul_nonneg (by norm_num) (primitive_planar_weight_nonneg P j)
  have heK := mul_nonneg he.le hK0
  have hek := mul_le_mul_of_nonneg_left hK.le he.le
  have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk]; norm_num
  simp only [generalPlanarTypeWeight, ite_eq_left hk]
  calc
    _ ≤ 2 * primitivePlanarWeight P k * (xCritical * Real.exp (-e)) ^ (k - 2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx' _) hcoef
    _ = Real.exp (-e * ((k - 2 : ℕ) : ℝ)) *
        (2 * primitivePlanarWeight P k * xCritical ^ (k - 2)) := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hcoef (by positivity))
      apply Real.exp_le_exp.mpr
      rw [hcast]
      nlinarith only [he1, heK, hek]

include T MI in
private theorem qCap_count_integrable {g n : ℕ} (hg : 2 ≤ g) (K δ : ℝ) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      (qOversizedCapCount H X K δ : ℝ)) (wpProbability G g n) := by
  simp only [qOversizedCapCount, Nat.cast_sum]
  exact integrable_finsetSum _ (fun k _ => single_planar_integrable G T MI hg k δ)

include T MI in
/-- The oversized-cap first moment, preserving the exact effective scale Q.
This is used at both the bounded-density and dense pruning cutoffs. -/
theorem qOversizedCap_count_mean_bound_effective_scale :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ g n : ℕ, 2 ≤ g → 2 ≤ n →
        A ≤ min (2 * (g : ℝ) - 1) ((n - 1 : ℕ) : ℝ) →
        ∀ K δ : ℝ, 0 ≤ K → δ ∈ Icc (0 : ℝ) 1 →
          (∫ X : G.Moduli g n (fun _ => 0), (qOversizedCapCount H X K δ : ℝ)
            ∂wpProbability G g n) ≤
            C * (primitivePlanarEffectiveScale g n * δ ^ 2 * Real.exp (-denseEpsilon g n * K / 2)) := by
  obtain ⟨A, hA, hbound⟩ := actual_supercritical_one_waist_bound H T MI
  let W := generalPlanarTotalWeight P xCritical
  have hW : 0 ≤ W := general_planar_total_weight_nonneg P _ Analysis.xCritical_pos_parameter.le
  refine ⟨A, 3 * Real.exp 3 * (W + 1), hA, by positivity, ?_⟩
  intro g n hg hn hsize K δ hK hδ
  obtain ⟨hpos, hType⟩ := hbound g n hg hn hsize
  have hx := general_planar_saddle_mem g n (by omega) hn
  let E := Real.exp (2 - denseEpsilon g n * K / 2)
  let U := qLongWaistTypes n K
  have hsum : (∑ k ∈ U, generalPlanarTypeWeight P k xCritical) ≤ W :=
    (general_planar_type_weight_summable P xCritical
      ⟨Analysis.xCritical_pos_parameter.le, le_rfl⟩).sum_le_tsum _
      (fun k _ => general_planar_type_weight_nonneg P k _ Analysis.xCritical_pos_parameter.le)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hpoint (k : ℕ) (hk : k ∈ U) :
      (∫ X : G.Moduli g n (fun _ => 0), (H.planarCount X k δ : ℝ)
        ∂wpProbability G g n) ≤
        (3 * primitivePlanarEffectiveScale g n * δ ^ 2 * Real.exp 1 * E) * generalPlanarTypeWeight P k xCritical := by
    have hk' := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    have hw := qCap_weight_bound P hx hK hk'.1 (Finset.mem_filter.mp hk).2
    change _ ≤ E * generalPlanarTypeWeight P k xCritical at hw
    calc
      _ ≤ _ := hType k hk'.1 hk'.2 δ hδ.1
      _ ≤ (3 * primitivePlanarEffectiveScale g n * δ ^ 2 * (E * generalPlanarTypeWeight P k xCritical)) *
          Real.exp 1 := by
        have hleft := general_planar_type_weight_nonneg P k _ hx.1.le
        have hright := general_planar_type_weight_nonneg P k _ Analysis.xCritical_pos_parameter.le
        gcongr
        exact hδ.2
      _ = _ := by ring
  have hexp : Real.exp 1 * E = Real.exp 3 * Real.exp (-denseEpsilon g n * K / 2) := by
    dsimp [E]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [qOversizedCapCount, Nat.cast_sum]
  rw [integral_finsetSum _ (fun k _ => single_planar_integrable G T MI hg k δ)]
  calc
    _ ≤ ∑ k ∈ U, (3 * primitivePlanarEffectiveScale g n * δ ^ 2 * Real.exp 1 * E) *
        generalPlanarTypeWeight P k xCritical := Finset.sum_le_sum hpoint
    _ = (3 * primitivePlanarEffectiveScale g n * δ ^ 2 * (Real.exp 1 * E)) *
        (∑ k ∈ U, generalPlanarTypeWeight P k xCritical) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    _ ≤ (3 * primitivePlanarEffectiveScale g n * δ ^ 2 * (Real.exp 1 * E)) * (W + 1) :=
      mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) (by positivity)
    _ = _ := by rw [hexp]; ring

include T MI in
/-- The Q.2 first moment at a common length cutoff. The saddle deficit is
the exact source deficit, prior to specialization to the logarithmic cutoff. -/
theorem qOversizedCap_count_mean_bound :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ g n : ℕ, 2 ≤ g → 2 ≤ n →
        A ≤ min (2 * (g : ℝ) - 1) ((n - 1 : ℕ) : ℝ) →
        ∀ K δ : ℝ, 0 ≤ K → δ ∈ Icc (0 : ℝ) 1 →
          (∫ X : G.Moduli g n (fun _ => 0), (qOversizedCapCount H X K δ : ℝ)
            ∂wpProbability G g n) ≤
            C * ((n : ℝ) * δ ^ 2 * Real.exp (-denseEpsilon g n * K / 2)) := by
  obtain ⟨A,C,hA,hC,hbound⟩ := qOversizedCap_count_mean_bound_effective_scale H T MI
  let D : ℝ := xCritical / (4 * (2 * Real.pi ^ 2))
  have hD : 0 < D := div_pos Analysis.xCritical_pos_parameter (by positivity)
  refine ⟨A,C*D,hA,mul_pos hC hD,?_⟩
  intro g n hg hn hsize K δ hK hδ
  have hx := general_planar_saddle_mem g n (by omega) hn
  have hQ : primitivePlanarEffectiveScale g n ≤ D * (n : ℝ) := by
    unfold primitivePlanarEffectiveScale D
    rw [mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx.2.le (by positivity))
      (Nat.cast_nonneg _)
  refine (hbound g n hg hn hsize K δ hK hδ).trans ?_
  calc
    _ ≤ C * ((D * n) * δ ^ 2 * Real.exp (-denseEpsilon g n * K / 2)) := by
      gcongr
    _ = _ := by ring

include T MI in
theorem qOversizedCap_probability_le_mean {g n : ℕ} (hg : 2 ≤ g) (K δ : ℝ) :
    wpProbability G g n (qOversizedCapEvent H g n K δ) ≤
      ENNReal.ofReal (∫ X : G.Moduli g n (fun _ => 0), (qOversizedCapCount H X K δ : ℝ)
        ∂wpProbability G g n) := by
  have hi := qCap_count_integrable H T MI hg (n := n) K δ
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => by positivity))]
  apply meas_le_lintegral₀ hi.aemeasurable.ennreal_ofReal
  intro X hX
  have hx : (1 : ℕ) ≤ qOversizedCapCount H X K δ := hX
  simpa using ENNReal.ofReal_le_ofReal
    (show (1 : ℝ) ≤ (qOversizedCapCount H X K δ : ℝ) by exact_mod_cast hx)

include T MI in
/-- The mean of the oversized short-cap count tends to zero at the
    original logarithmic pruning cutoffs. -/
theorem qOversizedCap_ofReal_mean_tendsto_zero (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (C₁ : ℝ) (hC₁ : 4 ≤ C₁) :
    Tendsto (fun i => ENNReal.ofReal
      (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        (qOversizedCapCount H X (qWaistCutoff (gs i) (ns i) C₁) (qPruningLength (ns i)) : ℝ)
          ∂wpProbability G (gs i) (ns i))) atTop (𝓝 0) := by
  obtain ⟨A, C, _, hC, hbound⟩ := qOversizedCap_count_mean_bound H T MI
  obtain ⟨N, hN⟩ := exists_nat_gt A
  have hnat : Tendsto (fun i => (ns i : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hn)
  have hlim := hnat.const_div_atTop C
  have hupper := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  simp only [ENNReal.ofReal_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall (fun _ => zero_le))
  filter_upwards [hg.eventually_ge_atTop (N + 2), hn.eventually_ge_atTop (N + 2),
    (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 1] with i hgi hni hL
  have hgi2 : 2 ≤ gs i := by omega
  have hni2 : 2 ≤ ns i := by omega
  have hgR : (N : ℝ) + 2 ≤ gs i := by exact_mod_cast hgi
  have hnR : (N : ℝ) ≤ ((ns i - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ ns i - 1 by omega)
  have hs : A ≤ min (2 * (gs i : ℝ) - 1) ((ns i - 1 : ℕ) : ℝ) :=
    le_min (by linarith) (hN.le.trans hnR)
  let L := Real.log ((ns i : ℝ) + 2)
  let e := denseEpsilon (gs i) (ns i)
  let K := qWaistCutoff (gs i) (ns i) C₁
  let δ := qPruningLength (ns i)
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hx := general_planar_saddle_mem (gs i) (ns i) (by omega) hni2
  have he : 0 < e := sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  have hK : 0 ≤ K := by
    change 0 ≤ C₁ * L / e
    positivity
  have hδ : δ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hL0.le, inv_le_one_of_one_le₀ hL⟩
  have hKL : e * K = C₁ * L := by
    change e * (C₁ * L / e) = _
    field_simp
  have hExp : Real.exp (-e * K / 2) ≤ 1 / ((ns i : ℝ) + 2) ^ 2 := by
    calc
      _ = Real.exp (-(C₁ * L) / 2) := by rw [neg_mul, hKL]
      _ ≤ Real.exp (-(2 * L)) := Real.exp_le_exp.mpr (by
        nlinarith [mul_nonneg (show 0 ≤ C₁ - 4 by linarith) hL0.le])
      _ = _ := by
        rw [Real.exp_neg, two_mul, Real.exp_add]
        dsimp [L]
        rw [Real.exp_log (by positivity), inv_eq_one_div, pow_two]
  have hsmall : (ns i : ℝ) / ((ns i : ℝ) + 2)^2 ≤ 1 / ((ns i : ℝ) + 2) := by
    calc
      _ ≤ ((ns i : ℝ) + 2) / ((ns i : ℝ) + 2)^2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  refine ENNReal.ofReal_le_ofReal ((hbound (gs i) (ns i) hgi2 hni2 hs K δ hK hδ).trans ?_)
  change C * ((ns i : ℝ) * δ ^ 2 * Real.exp (-e * K / 2)) ≤ C / ((ns i : ℝ) + 2)
  have hpoint : (ns i : ℝ) * δ ^ 2 * Real.exp (-e * K / 2) ≤
      (ns i : ℝ) / ((ns i : ℝ) + 2)^2 := by
    calc
      _ ≤ (ns i : ℝ) * 1 * (1 / ((ns i : ℝ) + 2) ^ 2) := by
        gcongr
        exact pow_le_one₀ hδ.1 hδ.2
      _ = _ := by ring
  have h := mul_le_mul_of_nonneg_left (hpoint.trans hsmall) hC.le
  simpa only [mul_one_div] using h

include T MI in
/-- Oversized short caps occur with vanishing probability at the precise
logarithmic length and cusp cutoffs of Q.2. -/
theorem qOversizedCap_probability_tendsto_zero (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (C₁ : ℝ) (hC₁ : 4 ≤ C₁) :
    Tendsto (fun i => wpProbability G (gs i) (ns i)
      (qOversizedCapEvent H (gs i) (ns i) (qWaistCutoff (gs i) (ns i) C₁)
        (qPruningLength (ns i)))) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (qOversizedCap_ofReal_mean_tendsto_zero H T MI gs ns hg hn C₁ hC₁)
    (Eventually.of_forall (fun _ => zero_le))
  filter_upwards [hg.eventually_ge_atTop (2 : ℕ)] with i hgi
  exact qOversizedCap_probability_le_mean H T MI hgi _ _

end WP.V5.EndpointCuts
