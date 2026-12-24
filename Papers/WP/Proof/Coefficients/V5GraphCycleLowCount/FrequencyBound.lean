import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.FoldedCount

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open Finset

/-- The literal doubled-edge cycle frequency, also valid for the two-slot cycle. -/
def cycleFrequencyValue (m j : ℕ) : ℝ := 4*Real.sin (Real.pi*(j:ℝ)/(m:ℝ))^2

def cyclePositiveFrequencyCount (m : ℕ) (u : ℝ) : ℕ :=
  (univ.filter (fun j : Fin m => 0<cycleFrequencyValue m j.val ∧ cycleFrequencyValue m j.val≤u)).card

lemma folded_sine (m j : ℕ) (hm : 0 < m) (hj : j < m) :
    Real.sin (Real.pi*(j:ℝ)/(m:ℝ))=
      Real.sin (Real.pi*((min j (m-j):ℕ):ℝ)/(m:ℝ)) := by
  by_cases hd : j≤ m-j
  · rw [Nat.min_eq_left hd]
  · rw [Nat.min_eq_right (le_of_not_ge hd)]
    have hmr : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    have he : Real.pi*((m-j:ℕ):ℝ)/(m:ℝ)=Real.pi-Real.pi*(j:ℝ)/(m:ℝ) := by
      rw [Nat.cast_sub hj.le]
      field_simp
    rw [he,Real.sin_pi_sub]

lemma frequency_folded_lower (m j : ℕ) (hm : 0 < m) (hj : j < m) :
    16*((min j (m-j):ℕ):ℝ)^2≤(m:ℝ)^2*cycleFrequencyValue m j := by
  let d : ℕ := min j (m-j)
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  have hdl : d≤j := Nat.min_le_left _ _
  have hdr : d≤ m-j := Nat.min_le_right _ _
  have hd : 2*(d:ℝ)≤(m:ℝ) := by
    have h1 : (d:ℝ)≤j := by exact_mod_cast hdl
    have h2 : (d:ℝ)≤((m-j:ℕ):ℝ) := by exact_mod_cast hdr
    rw [Nat.cast_sub hj.le] at h2
    linarith
  have hangle0 : 0≤Real.pi*(d:ℝ)/(m:ℝ) := by positivity
  have hangle : Real.pi*(d:ℝ)/(m:ℝ)≤Real.pi/2 := by
    apply (div_le_iff₀ hmr).mpr
    nlinarith [Real.pi_pos]
  have hsin : 2*(d:ℝ)/(m:ℝ)≤Real.sin (Real.pi*(d:ℝ)/(m:ℝ)) := by
    convert Real.mul_le_sin hangle0 hangle using 1
    field_simp
  have hscaled := (div_le_iff₀ hmr).mp hsin
  have hsquared := sq_le_sq₀ (by positivity : (0:ℝ)≤2*d)
    (le_trans (by positivity : (0:ℝ)≤2*d) hscaled) |>.mpr hscaled
  rw [cycleFrequencyValue,folded_sine m j hm hj]
  change 16*(d:ℝ)^2≤(m:ℝ)^2*(4*Real.sin (Real.pi*(d:ℝ)/(m:ℝ))^2)
  nlinarith only [hsquared]

/-- The zero mode is excluded, so no additive constant appears, for every cycle length. -/
theorem cycle_positive_frequency_count_bound (m : ℕ) (u : ℝ) (hu : 0≤u) :
    (cyclePositiveFrequencyCount m u:ℝ)≤(m:ℝ)*Real.sqrt u/2 := by
  classical
  by_cases hm : m=0
  · subst m
    simp [cyclePositiveFrequencyCount]
  have hmp : 0 < m := Nat.pos_of_ne_zero hm
  let A : ℝ := (m:ℝ)*Real.sqrt u/4
  have hA : 0≤A := by positivity
  have hsub : univ.filter (fun j : Fin m => 0<cycleFrequencyValue m j.val ∧ cycleFrequencyValue m j.val≤u)⊆
      univ.filter (fun j : Fin m => 0<j.val ∧ ((min j.val (m-j.val):ℕ):ℝ)≤A) := by
    intro j hj
    obtain ⟨_,hpos,hbound⟩ := mem_filter.mp hj
    have hj0 : 0<j.val := by
      by_contra hz
      have he : j.val=0 := Nat.eq_zero_of_not_pos hz
      simp [cycleFrequencyValue,he] at hpos
    have hlow := frequency_folded_lower m j.val hmp j.isLt
    have hsq : 16*((min j.val (m-j.val):ℕ):ℝ)^2≤(m:ℝ)^2*u :=
      hlow.trans (mul_le_mul_of_nonneg_left hbound (sq_nonneg _))
    have hroot := Real.sq_sqrt hu
    have hb : ((min j.val (m-j.val):ℕ):ℝ)≤A := by
      dsimp only [A]
      rw [←hroot] at hsq
      have hsq' : (4*((min j.val (m-j.val):ℕ):ℝ))^2≤((m:ℝ)*Real.sqrt u)^2 := by
        nlinarith only [hsq]
      have hb := (sq_le_sq₀ (by positivity : (0:ℝ)≤4*((min j.val (m-j.val):ℕ):ℝ))
        (by positivity : (0:ℝ)≤(m:ℝ)*Real.sqrt u)).mp hsq'
      linarith
    exact mem_filter.mpr ⟨mem_univ _,hj0,hb⟩
  have hc := card_le_card hsub
  have hcR : (cyclePositiveFrequencyCount m u:ℝ)≤
      ((univ.filter (fun j : Fin m => 0<j.val ∧ ((min j.val (m-j.val):ℕ):ℝ)≤A)).card:ℝ) := by
    exact_mod_cast hc
  have hh := hcR.trans (folded_positive_count m A hA)
  dsimp only [A] at hh
  linarith

end WP.V5.CoefficientsVolume.GraphCycleLowCount
