import Papers.WP.Proof.Analysis.Painleve.CCH.NativeParameterRay

/-! Exact CCH (53), (54), (88), (89). Coordinate algebra adapted from the archived
Phase2 native-normal calculations; every statement is freshly kernel-checked here. -/
noncomputable section
namespace WP.Analysis.PainleveNativeParameter


def piNormalMatrix (q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(4-q)/8, (4+q)/8; (-4-q)/8, (4-q)/8]


def piNormalInverse (q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![4*(4-q)/(16+q^2), -4*(4+q)/(16+q^2);
    4*(4+q)/(16+q^2), 4*(4-q)/(16+q^2)]


def piNormalSlope : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-1/8, 1/8; -1/8, -1/8]


def piNativeRHS (q : ℂ) (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![u 1, u 0-q*u 1+(392/625 : ℂ)*q^4+(u 0)^2/2]


def piNormalF0 (q : ℂ) : Fin 2 → ℂ :=
  (4*(392/625 : ℂ)*q^4/(16+q^2)) • ![-(4+q), 4-q]


def piNormalG (q : ℂ) (y : Fin 2 → ℂ) : Fin 2 → ℂ :=
  (q^2/(16+q^2)) • (!![q-2, 4-q/2; -4-q/2, q+2]).mulVec y +
    (((4-q)*y 0+(4+q)*y 1)^2/(32*(16+q^2))) • ![-(4+q), 4-q]


def piNormalRHS (q : ℂ) (y : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-y 0, y 1] - (q/2) • y + piNormalF0 q + piNormalG q y

end WP.Analysis.PainleveNativeParameter

noncomputable section
namespace WP.Analysis.PainleveNativeParameter


lemma piNormalInverse_mul (q : ℂ) (hq : (16 : ℂ) + q^2 ≠ 0) :
    piNormalInverse q * piNormalMatrix q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [piNormalInverse, piNormalMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hq] <;> ring


lemma piNormal_jet_identity (q : ℂ) (y : Fin 2 → ℂ)
    (hq : (16 : ℂ) + q^2 ≠ 0) :
    (piNormalMatrix q).mulVec (piNormalRHS q y) -
      q^2 • (piNormalSlope.mulVec y) =
      piNativeRHS q ((piNormalMatrix q).mulVec y) := by
  ext i
  fin_cases i <;>
    simp [piNormalMatrix, piNormalRHS, piNormalF0, piNormalG, piNormalSlope,
      piNativeRHS, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail, Pi.smul_apply, smul_eq_mul] <;>
    field_simp [hq] <;> ring

end WP.Analysis.PainleveNativeParameter

noncomputable section
namespace WP.Analysis.PainleveNativeParameter


lemma hasDerivAt_piNormalForward
    (y : ℂ → Fin 2 → ℂ) (yd : Fin 2 → ℂ) (x : ℂ)
    (hx : x ≠ 0) (hy : HasDerivAt y yd x) :
    HasDerivAt
      (fun z => (piNormalMatrix z⁻¹).mulVec (y z))
      ((piNormalMatrix x⁻¹).mulVec yd -
        (x⁻¹)^2 • (piNormalSlope.mulVec (y x))) x := by
  have hq : HasDerivAt (fun z : ℂ => z⁻¹) (-(x⁻¹)^2) x := by
    simpa only [inv_pow] using hasDerivAt_inv hx
  have h0 := (hasDerivAt_pi.mp hy) (0 : Fin 2)
  have h1 := (hasDerivAt_pi.mp hy) (1 : Fin 2)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · have h := (((hq.const_sub 4).div_const 8).mul h0).add
      (((hq.const_add 4).div_const 8).mul h1)
    convert h using 1 <;>
      simp [piNormalMatrix, piNormalSlope, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.mul_def, Pi.add_def] <;>
      ring
  · have h := (((hq.const_sub (-4)).div_const 8).mul h0).add
      (((hq.const_sub 4).div_const 8).mul h1)
    convert h using 1 <;>
      simp [piNormalMatrix, piNormalSlope, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.mul_def, Pi.add_def] <;>
      ring


lemma piNormal_ode_iff_native_of_components
    (y : ℂ → Fin 2 → ℂ) (yd : Fin 2 → ℂ) (x : ℂ)
    (hf : HasDerivAt
      (fun z => (piNormalMatrix z⁻¹).mulVec (y z))
      ((piNormalMatrix x⁻¹).mulVec yd -
        (x⁻¹)^2 • (piNormalSlope.mulVec (y x))) x)
    (hinv : piNormalInverse x⁻¹ * piNormalMatrix x⁻¹ = 1)
    (hjet : (piNormalMatrix x⁻¹).mulVec (piNormalRHS x⁻¹ (y x)) -
      (x⁻¹)^2 • (piNormalSlope.mulVec (y x)) =
      piNativeRHS x⁻¹ ((piNormalMatrix x⁻¹).mulVec (y x))) :
    yd = piNormalRHS x⁻¹ (y x) ↔
      HasDerivAt
        (fun z => (piNormalMatrix z⁻¹).mulVec (y z))
        (piNativeRHS x⁻¹ ((piNormalMatrix x⁻¹).mulVec (y x))) x := by
  constructor
  · intro h
    simpa only [h, hjet] using hf
  · intro h
    have heq := hf.unique h
    have hm : (piNormalMatrix x⁻¹).mulVec yd =
        (piNormalMatrix x⁻¹).mulVec (piNormalRHS x⁻¹ (y x)) :=
      sub_left_inj.mp (heq.trans hjet.symm)
    have hleft := congrArg (fun v => (piNormalInverse x⁻¹).mulVec v) hm
    simpa only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using hleft


theorem piNormal_ode_iff_native
    (y : ℂ → Fin 2 → ℂ) (yd : Fin 2 → ℂ) (x : ℂ)
    (hx : x ≠ 0) (hden : (16 : ℂ) + (x⁻¹)^2 ≠ 0)
    (hy : HasDerivAt y yd x) :
    yd = piNormalRHS x⁻¹ (y x) ↔
      HasDerivAt
        (fun z => (piNormalMatrix z⁻¹).mulVec (y z))
        (piNativeRHS x⁻¹ ((piNormalMatrix x⁻¹).mulVec (y x))) x := by
  exact piNormal_ode_iff_native_of_components y yd x
    (hasDerivAt_piNormalForward y yd x hx hy)
    (piNormalInverse_mul x⁻¹ hden) (piNormal_jet_identity x⁻¹ (y x) hden)

end WP.Analysis.PainleveNativeParameter
