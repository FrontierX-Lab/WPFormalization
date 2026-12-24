import Papers.WP.Proof.Probability.StandardWiener

/-! The scalar Gaussian component that shifts one interval of the
original pinned Wiener bridge and leaves an earlier interval fixed. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal ENNReal ProbabilityTheory

namespace WP.V5.Brownian.TangentCoding

private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev wienerMeasure := standardWienerPathLaw.toMeasure

/-- An innovation from two disjoint increments with their total increment removed. -/
def flatBridgeInnovation (a b c d : ℝ≥0) (w : WienerPath) : ℝ :=
  let p := b-a
  let q := d-c
  (↑(q/(p+q) : ℝ≥0) : ℝ) * (w b-w a) + -(↑(p/(p+q) : ℝ≥0) : ℝ) * (w d-w c)

def flatBridgeInnovationVariance (a b c d : ℝ≥0) : ℝ≥0 :=
  let p := b-a
  let q := d-c
  p*q/(p+q)

theorem flatBridgeInnovationVariance_pos {a b c d : ℝ≥0}
    (hab : a < b) (hcd : c < d) :
    0 < flatBridgeInnovationVariance a b c d := by
  unfold flatBridgeInnovationVariance
  exact div_pos (mul_pos (tsub_pos_of_lt hab) (tsub_pos_of_lt hcd))
    (add_pos (tsub_pos_of_lt hab) (tsub_pos_of_lt hcd))

private theorem wiener_increment_hasLaw (a b : ℝ≥0) (hab : a ≤ b) :
    HasLaw (fun w : WienerPath => w b-w a) (gaussianReal 0 (b-a)) wienerMeasure := by
  have h := (coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.shift a).hasLaw_eval (b-a)
  change HasLaw (fun w : WienerPath => w (a+(b-a))-w a) (gaussianReal 0 (b-a)) wienerMeasure at h
  simpa only [add_comm a, tsub_add_cancel_of_le hab] using h

private theorem wiener_disjointIncrement_indep {a b c d : ℝ≥0}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    IndepFun (fun w : WienerPath => w b-w a) (fun w : WienerPath => w d-w c) wienerMeasure := by
  have h := (coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.indepFun_shift c).comp
    (measurable_pi_apply (d-c))
    ((measurable_pi_apply (⟨b, mem_Iic.mpr hbc⟩ : Iic c)).sub
      (measurable_pi_apply (⟨a, mem_Iic.mpr (hab.trans hbc)⟩ : Iic c)))
  change IndepFun (fun w : WienerPath => w (c+(d-c))-w c)
    (fun w : WienerPath => w b-w a) wienerMeasure at h
  rw [add_comm c, tsub_add_cancel_of_le hcd] at h
  exact h.symm

theorem flatBridgeInnovation_hasLaw {a b c d : ℝ≥0} (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) :
    HasLaw (flatBridgeInnovation a b c d) (gaussianReal 0 (flatBridgeInnovationVariance a b c d))
      wienerMeasure := by
  let p := b-a
  let q := d-c
  let A : ℝ := (q/(p+q) : ℝ≥0)
  let B : ℝ := -(↑(p/(p+q) : ℝ≥0) : ℝ)
  let L := fun w : WienerPath => w b-w a
  let R := fun w : WienerPath => w d-w c
  have hL : HasLaw L (gaussianReal 0 p) wienerMeasure := wiener_increment_hasLaw a b hab.le
  have hR : HasLaw R (gaussianReal 0 q) wienerMeasure := wiener_increment_hasLaw c d hcd.le
  have hInd : IndepFun L R wienerMeasure := wiener_disjointIncrement_indep hab.le hbc hcd.le
  have hScaled := hInd.comp (show Measurable (fun x : ℝ => A*x) by fun_prop)
    (show Measurable (fun x : ℝ => B*x) by fun_prop)
  have hSum := gaussianReal_add_gaussianReal_of_indepFun hScaled
    (gaussianReal_const_mul hL A) (gaussianReal_const_mul hR B)
  have hPQ : (0 : ℝ) < (p : ℝ) + (q : ℝ) :=
    add_pos (NNReal.coe_pos.mpr (tsub_pos_of_lt hab)) (NNReal.coe_pos.mpr (tsub_pos_of_lt hcd))
  have hVar : NNReal.mk (A^2) (sq_nonneg _) * p +
      NNReal.mk (B^2) (sq_nonneg _) * q = flatBridgeInnovationVariance a b c d := by
    apply NNReal.eq
    change ((A^2) * (p : ℝ) + (B^2) * (q : ℝ)) = ((p : ℝ)*(q : ℝ))/((p : ℝ)+(q : ℝ))
    dsimp only [A, B]
    simp only [NNReal.coe_div, NNReal.coe_add]
    field_simp [hPQ.ne']
    ring
  rw [mul_zero, mul_zero, add_zero, hVar] at hSum
  refine ⟨?_, hSum⟩
  unfold flatBridgeInnovation
  fun_prop

/-- The original bridge evaluation restricted to a time interval. -/
def unitBridgeCoordinate (t : ℝ≥0) (w : WienerPath) : ℝ := w t - (t:ℝ) * w 1

private theorem covariance_wiener_flatInnovation (a b c d t : ℝ≥0) :
    cov[(fun w : WienerPath => w t), flatBridgeInnovation a b c d; wienerMeasure] =
      (↑((d-c)/((b-a)+(d-c)) : ℝ≥0) : ℝ) *
        (↑(min t b) - ↑(min t a)) +
      -(↑((b-a)/((b-a)+(d-c)) : ℝ≥0) : ℝ) *
        (↑(min t d) - ↑(min t c)) := by
  let B := fun r (w : WienerPath) => w r
  have h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  have hLp (r : ℝ≥0) : MemLp (B r) 2 wienerMeasure := (h.hasLaw_eval r).hasGaussianLaw.memLp_two
  let u : ℝ := ((d-c)/((b-a)+(d-c)) : ℝ≥0)
  let v : ℝ := -(↑((b-a)/((b-a)+(d-c)) : ℝ≥0) : ℝ)
  let X := B b-B a
  let Y := B d-B c
  change cov[B t, (u • X) + (v • Y); wienerMeasure] = _
  rw [covariance_add_right (hLp t) (((hLp b).sub (hLp a)).const_smul u)
    (((hLp d).sub (hLp c)).const_smul v), covariance_smul_right, covariance_smul_right]
  rw [covariance_sub_right (hLp t) (hLp b) (hLp a),
    covariance_sub_right (hLp t) (hLp d) (hLp c)]
  simp only [B, h.covariance_eval, u, v]

theorem covariance_flatInnovation_earlier {a b c d t : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hd : d ≤ 1) (ht : t ≤ a) :
    cov[unitBridgeCoordinate t, flatBridgeInnovation a b c d; wienerMeasure] = 0 := by
  let ξ := flatBridgeInnovation a b c d
  let B := fun r (w : WienerPath) => w r
  have h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  have hLp (r : ℝ≥0) : MemLp (B r) 2 wienerMeasure := (h.hasLaw_eval r).hasGaussianLaw.memLp_two
  have hξ : MemLp ξ 2 wienerMeasure := by
    let u : ℝ := ((d-c)/((b-a)+(d-c)) : ℝ≥0)
    let v : ℝ := -(↑((b-a)/((b-a)+(d-c)) : ℝ≥0) : ℝ)
    change MemLp (u • (B b-B a) + v • (B d-B c)) 2 wienerMeasure
    exact (((hLp b).sub (hLp a)).const_smul u).add (((hLp d).sub (hLp c)).const_smul v)
  change cov[B t - (t : ℝ) • B 1, flatBridgeInnovation a b c d; wienerMeasure] = _
  rw [covariance_sub_left (hLp t) ((hLp 1).const_smul (t : ℝ)) hξ,
    covariance_smul_left, covariance_wiener_flatInnovation, covariance_wiener_flatInnovation]
  simp only [min_eq_left ht, min_eq_left (ht.trans hab), min_eq_left (ht.trans (hab.trans hbc)),
    min_eq_left (ht.trans (hab.trans (hbc.trans hcd))), sub_self, mul_zero, add_zero,
    min_eq_right hd, min_eq_right (hcd.trans hd),
    min_eq_right (hbc.trans (hcd.trans hd)), min_eq_right (hab.trans (hbc.trans (hcd.trans hd)))]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub hab, NNReal.coe_sub hcd]
  ring


theorem covariance_flatInnovation_later {a b c d t : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hd : d ≤ 1) (htb : b ≤ t) (htc : t ≤ c) :
    cov[unitBridgeCoordinate t, flatBridgeInnovation a b c d; wienerMeasure] =
      (flatBridgeInnovationVariance a b c d : ℝ) := by
  let ξ := flatBridgeInnovation a b c d
  let B := fun r (w : WienerPath) => w r
  have h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  have hLp (r : ℝ≥0) : MemLp (B r) 2 wienerMeasure := (h.hasLaw_eval r).hasGaussianLaw.memLp_two
  have hξ : MemLp ξ 2 wienerMeasure := by
    let u : ℝ := ((d-c)/((b-a)+(d-c)) : ℝ≥0)
    let v : ℝ := -(↑((b-a)/((b-a)+(d-c)) : ℝ≥0) : ℝ)
    change MemLp (u • (B b-B a) + v • (B d-B c)) 2 wienerMeasure
    exact (((hLp b).sub (hLp a)).const_smul u).add (((hLp d).sub (hLp c)).const_smul v)
  change cov[B t - (t : ℝ) • B 1, flatBridgeInnovation a b c d; wienerMeasure] = _
  rw [covariance_sub_left (hLp t) ((hLp 1).const_smul (t : ℝ)) hξ,
    covariance_smul_left, covariance_wiener_flatInnovation, covariance_wiener_flatInnovation]
  simp only [min_eq_right htb, min_eq_right (hab.trans htb),
    min_eq_left htc, min_eq_left (htc.trans hcd), sub_self, mul_zero, add_zero,
    min_eq_right hd, min_eq_right (hcd.trans hd), min_eq_right (hbc.trans (hcd.trans hd)),
    min_eq_right (hab.trans (hbc.trans (hcd.trans hd))), flatBridgeInnovationVariance,
    NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_sub hab, NNReal.coe_sub hcd]
  ring

private def bridgeIntervalTime {a b c : ℝ≥0} : Iic a ⊕ Icc b c → ℝ≥0 :=
  Sum.elim Subtype.val Subtype.val

private def bridgeIntervalShift {a b c : ℝ≥0} : Iic a ⊕ Icc b c → ℝ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

/-- The two bridge restrictions with the innovation removed from the later one. -/
def flatBridgeResidual (a b c d : ℝ≥0) (w : WienerPath) (t : Iic a ⊕ Icc b c) : ℝ :=
  unitBridgeCoordinate (bridgeIntervalTime t) w - bridgeIntervalShift t * flatBridgeInnovation a b c d w

private theorem measurableFlatBridgeInnovation (a b c d : ℝ≥0) :
    Measurable (flatBridgeInnovation a b c d) := by
  unfold flatBridgeInnovation
  fun_prop

private theorem measurableFlatBridgeResidual (a b c d : ℝ≥0) :
    Measurable (flatBridgeResidual a b c d) := by
  apply measurable_pi_iff.mpr
  intro t
  unfold flatBridgeResidual unitBridgeCoordinate
  exact ((ContinuousMap.measurable_eval _).sub
    (measurable_const.mul (ContinuousMap.measurable_eval _))).sub
      (measurable_const.mul (measurableFlatBridgeInnovation a b c d))

/-- The scalar Gaussian innovation is independent of the remaining original
bridge coordinate on the two unchanged time domains. -/
theorem flatBridgeInnovation_indep_flatBridgeResidual {a b c d : ℝ≥0}
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hd : d ≤ 1) :
    IndepFun (flatBridgeInnovation a b c d) (flatBridgeResidual a b c d) wienerMeasure := by
  classical
  let T := Iic a ⊕ Icc b c
  let B := fun t (w : WienerPath) => w t
  let ξ := flatBridgeInnovation a b c d
  let R := flatBridgeResidual a b c d
  let p := b-a
  let q := d-c
  let u : ℝ := (q/(p+q) : ℝ≥0)
  let v : ℝ := -(↑(p/(p+q) : ℝ≥0) : ℝ)
  let h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  let E (S : Finset ℝ≥0) (r : ℝ≥0) (hr : r ∈ S) : (S → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj ⟨r,hr⟩
  let X (S : Finset ℝ≥0) (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S) :
      (S → ℝ) →L[ℝ] ℝ :=
    u • (E S b hb - E S a ha) + v • (E S d hd - E S c hc)
  have hJoint : IsGaussianProcess (Sum.elim (fun _ : Unit => ξ) (fun j : T => fun w => R w j))
      wienerMeasure := by
    apply h.isGaussianProcess.of_isGaussianProcess
    rintro (_ | j)
    · exact ⟨{a,b,c,d}, X _ (by simp) (by simp) (by simp) (by simp), by
        simp [X, E, ξ, flatBridgeInnovation, u, v, p, q]⟩
    · let t := bridgeIntervalTime j
      let S : Finset ℝ≥0 := {t,1,a,b,c,d}
      refine ⟨S, E S t (by simp [S]) - (t:ℝ) • E S 1 (by simp [S]) -
        bridgeIntervalShift j • X S (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S]), ?_⟩
      simp [flatBridgeResidual, X, E, R, unitBridgeCoordinate, flatBridgeInnovation, u, v, p, q, t]
      intro w
      ring
  have hLaw := flatBridgeInnovation_hasLaw hab hbc hcd
  have hξ : MemLp ξ 2 wienerMeasure := hLaw.hasGaussianLaw.memLp_two
  have hself : cov[ξ, ξ; wienerMeasure] = (flatBridgeInnovationVariance a b c d : ℝ) := by
    rw [covariance_self hLaw.aemeasurable, hLaw.variance_eq, variance_id_gaussianReal]
  have hLp (r : ℝ≥0) : MemLp (B r) 2 wienerMeasure := (h.hasLaw_eval r).hasGaussianLaw.memLp_two
  have hInd : IndepFun (fun w (_ : Unit) => ξ w) R wienerMeasure := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero hJoint ?_ ?_ ?_
    · intro _
      exact hLaw.aemeasurable
    · intro j
      exact (measurable_pi_apply j).comp_aemeasurable (measurableFlatBridgeResidual a b c d).aemeasurable
    · intro _ j
      let t := bridgeIntervalTime j
      have ht : MemLp (unitBridgeCoordinate t) 2 wienerMeasure :=
        (hLp t).sub ((hLp 1).const_smul (t : ℝ))
      change cov[ξ, unitBridgeCoordinate t - bridgeIntervalShift j • ξ; wienerMeasure] = 0
      rw [covariance_sub_right hξ ht (hξ.const_smul (bridgeIntervalShift j)), covariance_smul_right,
        covariance_comm ξ (unitBridgeCoordinate t), hself]
      cases j with
      | inl w =>
        change cov[unitBridgeCoordinate w.val, ξ; wienerMeasure] -
          0 * (flatBridgeInnovationVariance a b c d : ℝ) = 0
        rw [covariance_flatInnovation_earlier hab.le hbc hcd.le hd (mem_Iic.mp w.property)]
        ring
      | inr w =>
        change cov[unitBridgeCoordinate w.val, ξ; wienerMeasure] -
          1 * (flatBridgeInnovationVariance a b c d : ℝ) = 0
        rw [covariance_flatInnovation_later hab.le hbc hcd.le hd w.property.1 w.property.2]
        ring
  exact hInd.comp (measurable_pi_apply ()) measurable_id

end WP.V5.Brownian.TangentCoding
