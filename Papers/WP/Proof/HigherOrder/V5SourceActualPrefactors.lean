import Papers.WP.Proof.HigherOrder.V5SourceCentralCoefficient
import Papers.WP.Proof.Volumes.OriginFourierPrefactors

set_option maxHeartbeats 1600000
noncomputable section
namespace WP.HigherOrder.V5
open Set WP.Analysis WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma source_value_prefactor_difference (F M d : ℂ) (D ε : ℝ) (hD : 0 ≤ D)
    (hM : M ≠ 0) (hB : ‖M/d‖ ≤ D) (he : ‖F/M-1‖ ≤ ε) :
    ‖F/d-M/d‖ ≤ D*ε := by
  have hid : F/d-M/d=(M/d)*(F/M-1) := by field_simp
  rw [hid,norm_mul]
  exact mul_le_mul hB he (norm_nonneg _) hD

/-- Actual Q-prefactors for every k>=eta*h, using the genuine Poisson
central lower estimate and the same finite marked correction value. -/
lemma actual_source_prefactor_constants (η : ℝ) (hη : 0 < η) :
    ∃ D H : ℝ, 0 < D ∧ 1 < H ∧
      ∀ g p k : ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
      η*(complexity g p:ℝ) ≤ (k:ℝ) →
      ∀ x ∈ Ioo (0:ℝ) xCritical, (k:ℝ)=(complexity g p:ℝ)*Psi x →
        let σ := Real.sqrt ((complexity g p:ℝ)*euler Psi x)
        0 < extractionQ g p k ∧
        ∀ M z : ℂ, M=(markedModel g p (inverseY x)/Real.pi:ℂ)*z → ‖z‖ ≤ 2 →
          ‖M/((x:ℂ)^k*(σ:ℂ)*(extractionQ g p k:ℂ))‖ ≤ D := by
  obtain ⟨H0,_hH0,hbound⟩ := marked_model_saddle_prefactor_bound_nonTiny η hη
  let D : ℝ := 4*Real.sqrt (2*Real.pi)
  let H : ℝ := max 2 H0
  have hD : 0 < D := by dsimp only [D];positivity
  have hH : 1 < H := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨D,H,hD,hH,?_⟩
  intro g p k hs hg hk x hx hroot
  dsimp only
  let h : ℝ := complexity g p
  let σ : ℝ := Real.sqrt (h*euler Psi x)
  have hh1 : 1 ≤ h := (by norm_num : (1:ℝ)≤2).trans ((le_max_left _ _).trans hg)
  have hh : 0 < h := zero_lt_one.trans_le hh1
  have hrootH : H0 ≤ h := (le_max_right _ _).trans hg
  have hsqrt : Real.sqrt h ≤ h := (Real.sqrt_le_iff).mpr ⟨hh.le,by nlinarith⟩
  have hnonTiny : η*Real.sqrt h ≤ (k:ℝ) := (mul_le_mul_of_nonneg_left hsqrt hη.le).trans hk
  have hk1 : 1 ≤ k := by
    have hkpos : (0:ℝ)<k := (mul_pos hη hh).trans_le hk
    exact_mod_cast (show 0<k by exact_mod_cast hkpos)
  have hQ := extractionQ_pos_at_positive_saddle g p k hs x hh hk1 hx hroot
  have hM0 : markedModel g p 0 ≠ 0 := (markedModel_pos_parameter g p hs 0 ⟨le_rfl,y₀_pos⟩).ne'
  refine ⟨hQ,?_⟩
  intro M z hM hz
  have he := hbound g p k hrootH hnonTiny hs x hx hroot z hz
  dsimp only at he
  have hid : M/((x:ℂ)^k*(σ:ℂ)*(extractionQ g p k:ℂ)) =
      (((markedModel g p (inverseY x)/markedModel g p 0:ℝ):ℂ)*z)/
        ((x:ℂ)^k*(σ:ℂ)*((Real.pi*extractionQ g p k/markedModel g p 0:ℝ):ℂ)) := by
    rw [hM]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hM0]
  rw [hid]
  exact he

end WP.HigherOrder.V5
