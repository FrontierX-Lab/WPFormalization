import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.Definitions
import Papers.WP.Proof.Spectral.Supercritical.PlanarScores.OneWaist
import Papers.WP.Proof.RandomGeometry.GeneralPlanarTypeTailEvents
import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensitySaddle

/-! The (Q.4) count on the original WP space. The bound uses the all-length
one-waist integral with the varying physical radius for each cusp type. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.EndpointWaists
open Set MeasureTheory Filter WP.External WP.RandomGeometry
open WP.V5.Stage1.SinglePlanar WP.V5.Stage1.SupercriticalPlanarScore
open scoped BigOperators ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

/-- The original count summed over all stable cusp types above `K`.
The support restriction `k ≤ n` follows from the labeled cusp sets. -/
def qLongWaistCount {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (K u : ℝ) : ℕ :=
  ∑ k ∈ qLongWaistTypes n K, H.planarCount X k (qLongWaistRadius u k)

/-- An actual planar waist with the prescribed ratio is counted exactly
when its cusp allocation exceeds the cutoff. -/
theorem qLongWaistCount_pos_iff {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (K u : ℝ) :
    0 < qLongWaistCount H X K u ↔
      ∃ γ : H.Primitive g n X, ∃ S : Finset (Fin n),
        H.planarSide γ = some S ∧ K < (S.card : ℝ) ∧
        H.length γ ≤ qLongWaistRadius u S.card := by
  rw [qLongWaistCount, Finset.sum_pos_iff]
  constructor
  · rintro ⟨k, hk, hpos⟩
    obtain ⟨γ, hγ, S, hS, rfl⟩ := (generalPlanar_count_pos_iff H X k _).mp hpos
    exact ⟨γ, S, hS, (Finset.mem_filter.mp hk).2, hγ⟩
  · rintro ⟨γ, S, hS, hK, hγ⟩
    have hmax : S.card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ S
    refine ⟨S.card, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨H.planar_stable γ S hS, hmax⟩, hK⟩, ?_⟩
    exact (generalPlanar_count_pos_iff H X S.card _).mpr ⟨γ, hγ, S, hS, rfl⟩

include T MI in
theorem qLongWaistCount_integrable {g n : ℕ} (hg : 2 ≤ g) (K u : ℝ) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      (qLongWaistCount H X K u : ℝ)) (wpProbability G g n) := by
  simp only [qLongWaistCount, Nat.cast_sum]
  exact integrable_finsetSum _ (fun k _ =>
    single_planar_integrable G T MI hg k (qLongWaistRadius u k))

include T MI in
/-- The physical first moment with the exact effective scale Q, over every
real cutoff and nonnegative ratio threshold. -/
theorem qLongWaistCount_mean_bound_effective_scale :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ g n : ℕ, 2 ≤ g → 2 ≤ n →
        A ≤ min (2 * (g : ℝ) - 1) ((n - 1 : ℕ) : ℝ) →
        ∀ K u : ℝ, 0 ≤ u →
          (∫ X : G.Moduli g n (fun _ => 0), (qLongWaistCount H X K u : ℝ)
            ∂wpProbability G g n) ≤
            C * (primitivePlanarEffectiveScale g n * u ^ 2 *
              ∑ k ∈ qLongWaistTypes n K, qLongWaistWeight P (primitiveSaddleX g n) u k) := by
  obtain ⟨A, hA, hbound⟩ := actual_supercritical_one_waist_bound H T MI
  refine ⟨A, 3 * (2 * Real.pi) ^ 2, hA, by positivity, ?_⟩
  intro g n hg hn hsize K u hu
  obtain ⟨_, hType⟩ := hbound g n hg hn hsize
  simp only [qLongWaistCount, Nat.cast_sum]
  rw [integral_finsetSum _ (fun k _ =>
    single_planar_integrable G T MI hg k (qLongWaistRadius u k))]
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hk' := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
  have hk0 : 0 ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk'.1
    linarith
  have hL : 0 ≤ qLongWaistRadius u k := by unfold qLongWaistRadius; positivity
  calc
    _ ≤ 3 * primitivePlanarEffectiveScale g n * qLongWaistRadius u k ^ 2 *
        generalPlanarTypeWeight P k (primitiveSaddleX g n) *
        Real.exp (qLongWaistRadius u k) :=
      hType k hk'.1 hk'.2 _ hL
    _ = _ := by unfold qLongWaistWeight qLongWaistRadius; ring

include T MI in
/-- The physical first-moment estimate in (Q.4), uniformly over every real
cutoff and nonnegative ratio threshold. The finite sum uses the full range
of possible cusp allocations. -/
theorem qLongWaistCount_mean_bound :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ g n : ℕ, 2 ≤ g → 2 ≤ n →
        A ≤ min (2 * (g : ℝ) - 1) ((n - 1 : ℕ) : ℝ) →
        ∀ K u : ℝ, 0 ≤ u →
          (∫ X : G.Moduli g n (fun _ => 0), (qLongWaistCount H X K u : ℝ)
            ∂wpProbability G g n) ≤
            C * ((n : ℝ) * u ^ 2 *
              ∑ k ∈ qLongWaistTypes n K, qLongWaistWeight P (primitiveSaddleX g n) u k) := by
  obtain ⟨A,C,hA,hC,hbound⟩ := qLongWaistCount_mean_bound_effective_scale H T MI
  let D : ℝ := xCritical / (4 * (2 * Real.pi ^ 2))
  have hD : 0 < D := div_pos Analysis.xCritical_pos_parameter (by positivity)
  refine ⟨A,C*D,hA,mul_pos hC hD,?_⟩
  intro g n hg hn hsize K u hu
  have hx := primitive_saddle_mem_closed g n (by omega)
  have hQ : primitivePlanarEffectiveScale g n ≤ D * (n : ℝ) := by
    unfold primitivePlanarEffectiveScale D
    rw [mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx.2 (by positivity))
      (Nat.cast_nonneg _)
  have hw : 0 ≤ ∑ k ∈ qLongWaistTypes n K, qLongWaistWeight P (primitiveSaddleX g n) u k := by
    apply Finset.sum_nonneg
    intro k hk
    unfold qLongWaistWeight
    exact mul_nonneg (mul_nonneg (sq_nonneg _)
      (general_planar_type_weight_nonneg P k _ hx.1)) (Real.exp_pos _).le
  refine (hbound g n hg hn hsize K u hu).trans ?_
  calc
    _ ≤ C * ((D * n) * u^2 * ∑ k ∈ qLongWaistTypes n K,
        qLongWaistWeight P (primitiveSaddleX g n) u k) := by gcongr
    _ = _ := by ring

/-- The actual event of at least one (Q.4) waist. -/
def qLongWaistEvent (g n : ℕ) (K u : ℝ) :
    Set (G.Moduli g n (fun _ => 0)) :=
  {X | 0 < qLongWaistCount H X K u}

theorem qLongWaistEvent_measurable (g n : ℕ) (K u : ℝ) :
    MeasurableSet (qLongWaistEvent H g n K u) := by
  apply measurableSet_lt measurable_const
  exact Finset.measurable_sum _ (fun k _ => H.measurable_planarCount g n k _)

include T MI in
theorem qLongWaistEvent_probability_le_mean {g n : ℕ} (hg : 2 ≤ g) (K u : ℝ) :
    wpProbability G g n (qLongWaistEvent H g n K u) ≤
      ENNReal.ofReal (∫ X : G.Moduli g n (fun _ => 0),
        (qLongWaistCount H X K u : ℝ) ∂wpProbability G g n) := by
  have hi := qLongWaistCount_integrable H T MI hg (n := n) K u
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => by positivity))]
  apply meas_le_lintegral₀ hi.aemeasurable.ennreal_ofReal
  intro X hX
  have hx : (1 : ℕ) ≤ qLongWaistCount H X K u := hX
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ qLongWaistCount H X K u by
    exact_mod_cast hx)

end WP.V5.EndpointWaists
