import Papers.WP.Proof.Spectral.Hecke.ClassicalEstimates

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeProfileProof
open Set Filter Real WP.V5.Task2.CriticalMoving
open scoped Topology

lemma heckeExponent_continuousOn : ContinuousOn heckeExponent (Ici (2:ℝ)) := by
  exact hecke_exponent_estimates.2.2.1

lemma heckeExponent_bounds_closed (w : ℝ) (hw : 2≤w) :
    1/2<heckeExponent w ∧ heckeExponent w≤1 := by
  obtain ⟨h2,hanti,_,hbd,_,_⟩:=hecke_exponent_estimates
  rcases eq_or_lt_of_le hw with heq|hgt
  · subst w
    rw [h2]
    norm_num
  · exact ⟨(hbd w hgt).1,le_of_lt (by simpa only [h2] using hanti (show (2:ℝ)∈Ici 2 by simp) hw hgt)⟩

lemma heckeDeficit_continuousOn : ContinuousOn heckeDeficit (Ici (2:ℝ)) :=
  (heckeExponent_continuousOn.sub continuousOn_const).pow 2

lemma heckeDeficit_strictAntiOn : StrictAntiOn heckeDeficit (Ici (2:ℝ)) := by
  intro u hu v hv huv
  have hd:=hecke_exponent_estimates.2.1 hu hv huv
  have hu':=(heckeExponent_bounds_closed u hu).1
  have hv':=(heckeExponent_bounds_closed v hv).1
  unfold heckeDeficit
  nlinarith [mul_pos (sub_pos.mpr hd) (show 0<heckeExponent u+heckeExponent v-1 by linarith)]

lemma heckeDeficit_at_two : heckeDeficit 2=1/4 := by
  unfold heckeDeficit
  rw [hecke_exponent_estimates.1]
  norm_num

lemma heckeDeficit_tendsto_zero : Tendsto heckeDeficit atTop (𝓝 0) := by
  have h:=hecke_exponent_estimates.2.2.2.2.1
  change Tendsto (fun w : ℝ=>(heckeExponent w-1/2)^2) atTop (𝓝 0)
  simpa only [sub_self,zero_pow (by decide : (2:ℕ)≠0)] using
    (h.sub_const (1/2:ℝ)).pow 2

lemma heckeDeficit_bounds_closed (w : ℝ) (hw : 2≤w) :
    0<heckeDeficit w ∧ heckeDeficit w≤1/4 := by
  obtain ⟨hl,hu⟩:=heckeExponent_bounds_closed w hw
  unfold heckeDeficit
  constructor
  · exact sq_pos_of_pos (by linarith)
  · nlinarith [mul_nonneg (show 0≤heckeExponent w-1/2 by linarith)
      (show 0≤1-heckeExponent w by linarith)]

end WP.V5.Spectral.HeckeProfileProof
