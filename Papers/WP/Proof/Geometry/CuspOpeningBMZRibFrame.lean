import Papers.WP.Proof.Geometry.CuspOpeningAxisTransport

/-! Appendix O, (O.3). Normalize the actual BMZ affine rib pairing by
the real projective frame determined by its three ideal endpoints. -/

noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

/-- The actual affine rib isometry in the BMZ Euclidean normalization. -/
def bmzRibGenerator (q : ℝ) (hq : 1 < q) : SL(2,ℝ) :=
  ⟨!![q,(q-1)^2/q;0,q⁻¹], by
    have hq₀ : q ≠ 0 := by linarith
    simp [Matrix.det_fin_two,hq₀]⟩

private theorem bmzRibFrame_scale_pos (q : ℝ) (hq : 1 < q) :
    0 < Real.sqrt (2*q*(q-1)) := Real.sqrt_pos.2 (by positivity)

/-- The map `1 - (q/(q-1))*((z+1)/(z-1))` is represented by this
positive determinant-one normalization. -/
def bmzRibFrame (q : ℝ) (hq : 1 < q) : SL(2,ℝ) :=
  let s := Real.sqrt (2*q*(q-1))
  ⟨!![-1/s,(1-2*q)/s;(q-1)/s,(1-q)/s], by
    have hs : 0 < s := bmzRibFrame_scale_pos q hq
    have hSq : s^2 = 2*q*(q-1) := Real.sq_sqrt (by positivity)
    rw [Matrix.det_fin_two]
    change (-1/s)*((1-q)/s) - ((1-2*q)/s)*((q-1)/s) = 1
    field_simp [hs.ne']
    nlinarith only [hSq]⟩

/-- The three ideal endpoints of the same BMZ leaf are sent to
(1,0,infty). The displayed homogeneous lifts have nonzero factors
for every positive boundary length. -/
theorem bmz_rib_frame_ideal_endpoints (q : ℝ) (hq : 1 < q) :
    let s := Real.sqrt (2*q*(q-1))
    let A := (bmzRibFrame q hq).val
    A.mulVec ![-1,1] = (-(2*(q-1))/s) • ![1,1] ∧
      A.mulVec ![1-2*q,1] = (-(2*q*(q-1))/s) • ![0,1] ∧
      A.mulVec ![1,1] = (-(2*q)/s) • ![1,0] := by
  intro s A
  have hs : s ≠ 0 := (bmzRibFrame_scale_pos q hq).ne'
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    simp [A,bmzRibFrame,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>
    dsimp only [s] at * <;> field_simp [hs] <;> ring

/-- The normalized generator in (O.3) is literally the conjugate of
the inverse physical rib pairing, as real determinant-one matrices. -/
theorem bmz_rib_generator_conjugates_to_openingMatrix (q : ℝ) (hq : 1 < q) :
    bmzRibFrame q hq * (bmzRibGenerator q hq)⁻¹ * (bmzRibFrame q hq)⁻¹ =
      openingMatrix (q+q⁻¹-2) := by
  let R := bmzRibFrame q hq
  let P := bmzRibGenerator q hq
  let D := openingMatrix (q+q⁻¹-2)
  suffices h : D*R*P = R by
    calc
      R*P⁻¹*R⁻¹ = (D*R*P)*P⁻¹*R⁻¹ := congrArg (fun t => t*P⁻¹*R⁻¹) h.symm
      _ = D := by group
  have hq₀ : q ≠ 0 := by linarith
  let s := Real.sqrt (2*q*(q-1))
  have hs : s ≠ 0 := (bmzRibFrame_scale_pos q hq).ne'
  apply Subtype.ext
  change (!![1+(q+q⁻¹-2),1;q+q⁻¹-2,1] *
    !![-1/s,(1-2*q)/s;(q-1)/s,(1-q)/s] *
    !![q,(q-1)^2/q;0,q⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-1/s,(1-2*q)/s;(q-1)/s,(1-q)/s]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp [hq₀,hs] <;> ring

/-- The parameter (q=e^{L/2}) in the original physical opening
formula agrees with the strength already used by the wedge estimates. -/
theorem bmz_rib_generator_opening_physical_length {L : ℝ} (hL : 0 < L) :
    let q := Real.exp (L/2)
    let hq : 1 < q := Real.one_lt_exp_iff.2 (by positivity)
    bmzRibFrame q hq * (bmzRibGenerator q hq)⁻¹ * (bmzRibFrame q hq)⁻¹ =
      openingMatrix (openingStrength L) := by
  intro q hq
  rw [bmz_rib_generator_conjugates_to_openingMatrix]
  congr 1
  change Real.exp (L/2) + (Real.exp (L/2))⁻¹ - 2 = openingStrength L
  rw [←Real.exp_neg]
  have h := openingStrength_trace L
  rw [Real.cosh_eq] at h
  linarith only [h,show -(L/2) = -L/2 by ring]

/-- Equation (O.3) on the actual inverse rib pairing, with the physical
boundary length and the determinant-one trace in the same frame. -/
theorem bmz_normalized_rib_map_and_trace {L : ℝ} (hL : 0 < L) :
    let q := Real.exp (L/2)
    let hq : 1 < q := Real.one_lt_exp_iff.2 (by positivity)
    let d := openingStrength L
    let A := bmzRibFrame q hq * (bmzRibGenerator q hq)⁻¹ * (bmzRibFrame q hq)⁻¹
    (∀ z : ℍ, ((A • z : ℍ) : ℂ) =
      ((1+(d:ℂ))*(z:ℂ)+1)/((d:ℂ)*(z:ℂ)+1)) ∧
      Matrix.trace A.val = 2+d ∧ 2+d = 2*Real.cosh (L/2) := by
  intro q hq d A
  have hA : A = openingMatrix d := bmz_rib_generator_opening_physical_length hL
  refine ⟨?_,?_,openingStrength_trace L⟩
  · intro z
    rw [hA,openingMatrix_smul_coe]
    simp only [openingMobius,Complex.ofReal_add,Complex.ofReal_one]
  · rw [hA,openingMatrix_trace]

end WP.V5.CuspOpening
