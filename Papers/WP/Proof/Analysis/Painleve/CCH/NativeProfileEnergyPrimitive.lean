import Papers.WP.Proof.Analysis.Painleve.CCH.ActualEntranceTransversality

/-! The rational primitive of the original profile's energy flux.
It is not a replacement for actual native energy or a period integral. -/
noncomputable section
namespace WP.Analysis.PainleveEntranceEnergy
open Set Complex
open WP.Analysis.PainleveLogEntrance WP.Analysis.PainleveActualEntry
open WP.Analysis.PainleveEntranceSequence WP.Analysis.PainleveSectorStable

/-- Original autonomous profile velocity in the native x coordinate. -/
def profileVelocity (q : ℂ) : ℂ := -q * entranceProfileD1 q

/-- Explicit primitive, normalized at zero, of twice the profile kinetic flux. -/
def profileEnergyPrimitive (q : ℂ) : ℂ :=
  48 * q ^ 2 * (q ^ 3 - 60 * q ^ 2 - 720 * q - 25920) / (5 * (q - 12) ^ 5)

def entranceEnergyCoefficient : ℂ := 8 * (3 + (Real.sqrt 3 : ℂ) * I) / 5

lemma profileEnergyPrimitive_zero : profileEnergyPrimitive 0 = 0 := by
  norm_num [profileEnergyPrimitive]

lemma profileEnergyPrimitive_hasDerivAt {q : ℂ} (hq : q ≠ 12) :
    HasDerivAt profileEnergyPrimitive (2 * q * entranceProfileD1 q ^ 2) q := by
  have hN : HasDerivAt (fun q : ℂ => q ^ 3 - 60 * q ^ 2 - 720 * q - 25920)
      (3 * q ^ 2 - 120 * q - 720) q := by
    convert ((((hasDerivAt_id q).pow 3).sub
      (((hasDerivAt_id q).pow 2).const_mul 60)).sub
        ((hasDerivAt_id q).const_mul 720)).sub_const 25920 using 1
    · ext x
      dsimp
    · dsimp
      ring
  have hd := ((((hasDerivAt_id q).pow 2).const_mul 48).mul hN).div
    ((((hasDerivAt_id q).sub_const 12).pow 5).const_mul 5)
    (mul_ne_zero (by norm_num) (pow_ne_zero 5 (sub_ne_zero.mpr hq)))
  convert hd using 1
  · rfl
  · dsimp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
    unfold entranceProfileD1
    field_simp
    ring

lemma profileEnergyPrimitive_flux {q : ℂ} (hq : q ≠ 12) :
    q * deriv profileEnergyPrimitive q = 2 * profileVelocity q ^ 2 := by
  rw [(profileEnergyPrimitive_hasDerivAt hq).deriv]
  unfold profileVelocity
  ring

lemma profileEnergyPrimitive_at_entry :
    profileEnergyPrimitive entryTargetPhase = entranceEnergyCoefficient := by
  have hq : entryTargetPhase ≠ 12 := phase_ne_twelve_of_re (by rw [entryTargetPhase_re]; norm_num)
  unfold profileEnergyPrimitive entranceEnergyCoefficient
  field_simp [sub_ne_zero.mpr hq]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs3 := congrArg (fun x : ℝ => x * Real.sqrt 3) hs
  have hs4 := congrArg (fun x : ℝ => x ^ 2) hs
  have hs5 := congrArg (fun x : ℝ => x ^ 2 * Real.sqrt 3) hs
  apply Complex.ext <;> simp [entryTargetPhase, Complex.mul_re, Complex.mul_im, pow_succ]
  all_goals nlinarith [hs, hs3, hs4, hs5]

/-- The actual phase follows its curved principal-gauge path, rather than
an assumed ray in the q plane. The inverse-coordinate correction is retained. -/
lemma profileEnergyPrimitive_horizontal_chain (z₀ : ℂ) (u : ℝ)
    (hz : z₀ - (u : ℂ) ∈ slitPlane) (hq : entrancePhase (z₀ - (u : ℂ)) ≠ 12) :
    HasDerivAt (fun t : ℝ => profileEnergyPrimitive (entrancePhase (z₀ - (t : ℂ))))
      (2 * profileVelocity (entrancePhase (z₀ - (u : ℂ))) ^ 2 *
        (1 + 1 / (2 * (z₀ - (u : ℂ))))) u := by
  have hp := (hasDerivAt_const (u : ℂ) z₀).sub (hasDerivAt_id (u : ℂ))
  have hd := (((profileEnergyPrimitive_hasDerivAt hq).comp (z₀ - (u : ℂ))
    (entrancePhase_hasDerivAt hz)).comp (u : ℂ) hp).comp_ofReal
  convert hd using 1
  · rfl
  · unfold profileVelocity nativeLogDerivative
    ring

end WP.Analysis.PainleveEntranceEnergy
