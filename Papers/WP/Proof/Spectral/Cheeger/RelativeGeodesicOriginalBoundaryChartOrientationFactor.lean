import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualOriginalContourOrientation

/-! A positively oriented graph chart computes the same sign as the
fixed original side, with the written direction of the contour arc. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Filter Function Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane

namespace WP.Spectral.RelativeGeodesic

private theorem original_coordinate_wedge_det
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (a b : ℝ × ℝ) :
    (e a).1 * (e b).2 - (e b).1 * (e a).2 =
      e.toContinuousLinearMap.det * (a.1*b.2-b.1*a.2) := by
  let D := ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b)
  have h₁ : D (1,0) = a := by simp [D]
  have h₂ : D (0,1) = b := by simp [D]
  have he := LinearMap.det_comp e.toLinearEquiv.toLinearMap D.toLinearMap
  change (e.toContinuousLinearMap.comp D).det = e.toContinuousLinearMap.det * D.det at he
  rw [original_realPair_det (e.toContinuousLinearMap.comp D),original_realPair_det D] at he
  simp only [ContinuousLinearMap.comp_apply,h₁,h₂] at he
  exact he

/-- The actual left normal sign is preserved when the same written
contour is read on another original deck sheet. -/
theorem original_contour_orientation_pos_after_deck_change
    (P : SL(2, ℝ)) (u : ℝ × ℝ → ℝ) (q : ℝ → ℝ × ℝ) (t s : ℝ)
    (hu : ContDiff ℝ 1 u) (hq : ContDiff ℝ 1 q) (hQ : deriv q t ≠ 0)
    (hU0 : u ∘ q =ᶠ[𝓝 t] fun _ => 0)
    (hShift0 : u ∘ originalLogHeightFrame P ∘ q =ᶠ[𝓝 t] fun _ => 0)
    (hReg : fderiv ℝ u (originalLogHeightFrame P (q t)) ≠ 0)
    (hSign : ∀ᶠ p in 𝓝 (q t), SignType.sign (u p) =
      SignType.sign (u (originalLogHeightFrame P p)))
    (hPos : 0 < s * fderiv ℝ u (q t) (originalLeftNormal (deriv q t))) :
    0 < s * fderiv ℝ u (originalLogHeightFrame P (q t))
      (originalLeftNormal (deriv (originalLogHeightFrame P ∘ q) t)) := by
  let M := originalLogHeightFrame P
  let T := fderiv ℝ M (q t)
  let L := fderiv ℝ u (M (q t))
  let v := deriv q t
  have hM := (contDiff_originalLogHeightFrame P).differentiable (by simp) (q t)
  have hv := hq.differentiable one_ne_zero t
  have hD := (hu.differentiable one_ne_zero (M (q t))).hasFDerivAt.comp (q t) hM.hasFDerivAt
  have hDet := originalLogHeightAreaDensity_frame P (q t)
  have hρ (p : ℝ × ℝ) : 0 < originalLogHeightAreaDensity p := by
    rw [originalLogHeightAreaDensity_eq_exp]
    exact Real.exp_pos _
  have hT : 0 < T.det := by
    have h : 0 < T.det * originalLogHeightAreaDensity (M (q t)) := hDet.symm ▸ hρ (q t)
    exact pos_of_mul_pos_left h (hρ _).le
  have hKer : T.toLinearMap.ker = ⊥ := by
    by_contra hn
    exact hT.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  have hInj : Injective T := LinearMap.ker_eq_bot.mp hKer
  have hSurj : Surjective T := LinearMap.injective_iff_surjective.mp hInj
  have hN : fderiv ℝ (u ∘ M) (q t) ≠ 0 := by
    rw [hD.fderiv]
    intro h
    apply hReg
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨q,hq⟩ := hSurj z
    have hQ := congrArg (fun B : (ℝ × ℝ) →L[ℝ] ℝ => B q) h
    change L (T q) = 0 at hQ
    exact hq ▸ hQ
  have h := original_contour_orientation_agrees_with_signed_graph u (u ∘ M) q t s
    (hu.differentiable one_ne_zero (q t)) hD.differentiableAt hv hQ hU0 hShift0 hSign hN hPos
  rw [hD.fderiv] at h
  have hDer := (hM.hasFDerivAt.comp_hasDerivAt t hv.hasDerivAt)
  have hTan : L (T v) = 0 := by
    have hZ := (hu.differentiable one_ne_zero (M (q t))).hasFDerivAt.comp_hasDerivAt t hDer
    have hZ' := (hZ.congr_of_eventuallyEq hShift0.symm).deriv
    change deriv (fun _ : ℝ => (0 : ℝ)) t = L (T v) at hZ'
    rw [deriv_const] at hZ'
    exact hZ'.symm
  have hTv : T v ≠ 0 := fun hz => hQ (hInj (hz.trans T.map_zero.symm))
  rw [hDer.deriv]
  exact original_left_normal_sign_pos_of_positive_differential T hT L v hQ hTv hTan s h

private theorem original_sign_value_eq_of_same_positive_test (s t r : ℝ)
    (hs : |s| = 1) (ht : |t| = 1) (hsr : 0 < s*r) (htr : 0 < t*r) : s = t := by
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hs with h | h <;>
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ht with h' | h' <;>
    rw [h,h'] <;> simp [h,h'] at hsr htr <;> linarith

/-- The product of the graph-side orientation and the horizontal arc
orientation equals the actual original boundary sign. -/
theorem original_graph_parameter_sign_eq_side_orientation
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (he : 0 < e.toContinuousLinearMap.det)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (above : Bool)
    (q : ℝ → ℝ × ℝ) (hq : ContDiff ℝ 1 q) (t a b s : ℝ) (hab : a < b)
    (hQ : deriv q t ≠ 0) (u : ℝ × ℝ → ℝ) (hu : DifferentiableAt ℝ u (q t))
    (hU0 : u ∘ q =ᶠ[𝓝 t] fun _ => 0)
    (hCurve : ∀ᶠ l in 𝓝 t, (e (q l)).2 = g (e (q l)).1)
    (hMon : let θ (l : ℝ) := (e (q l)).1
      (0 < deriv θ t ∧ StrictMonoOn θ (Icc a b)) ∨
        (deriv θ t < 0 ∧ StrictAntiOn θ (Icc a b)))
    (hSign : ∀ᶠ p in 𝓝 (q t),
      SignType.sign (u p) = SignType.sign ((if above then 1 else -1 : ℝ) * ((e p).2-g (e p).1)))
    (hs : |s| = 1) (hPos : 0 < s * fderiv ℝ u (q t) (originalLeftNormal (deriv q t))) :
    (if above then 1 else -1 : ℝ) *
      (if (e (q a)).1 ≤ (e (q b)).1 then 1 else -1 : ℝ) = s := by
  let σ : ℝ := if above then 1 else -1
  let θ (l : ℝ) := (e (q l)).1
  let v := deriv q t
  let n := originalLeftNormal v
  let G (p : ℝ × ℝ) := (e p).2 - g (e p).1
  let H (p : ℝ × ℝ) := σ * G p
  let a₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp e.toContinuousLinearMap
  let a₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp e.toContinuousLinearMap
  have ht := hq.differentiable one_ne_zero t
  have hθ := a₁.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt
  have hθ' : deriv θ t = (e v).1 := hθ.deriv
  have hg' := (hg.differentiable one_ne_zero (θ t)).hasDerivAt.comp t hθ
  have hCurve' : a₂ ∘ q =ᶠ[𝓝 t] g ∘ θ := hCurve
  have hv' := (a₂.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).congr_of_eventuallyEq hCurve'.symm
  have hSlope : (e v).2 = deriv g (θ t) * (e v).1 := hv'.unique hg'
  have hgD := (hg.differentiable one_ne_zero (θ t)).hasFDerivAt.comp (q t) a₁.hasFDerivAt
  have hG := a₂.hasFDerivAt.sub hgD
  change HasFDerivAt G _ (q t) at hG
  have hGD : fderiv ℝ G (q t) n = (e n).2 - deriv g (θ t) * (e n).1 := by
    rw [hG.fderiv]
    change (e n).2 - fderiv ℝ g (θ t) ((e n).1) = _
    rw [← fderiv_apply_one_eq_deriv]
    have hHom : fderiv ℝ g (θ t) ((e n).1) = (e n).1 * fderiv ℝ g (θ t) 1 := by
      have h := (fderiv ℝ g (θ t)).map_smul ((e n).1) (1 : ℝ)
      simpa only [smul_eq_mul,mul_one] using h
    rw [hHom,mul_comm ((e n).1)]
  have hV : 0 < v.1^2+v.2^2 := by
    by_contra! h
    apply hQ
    apply Prod.ext <;> change _ = (0 : ℝ) <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  have hProd : 0 < deriv θ t * fderiv ℝ G (q t) n := by
    rw [hGD,hθ',mul_sub]
    have heq := original_coordinate_wedge_det e v n
    rw [hSlope] at heq
    rw [show (e v).1*(e n).2-(e v).1*(deriv g (θ t)*(e n).1) =
      (e v).1*(e n).2-(e n).1*(deriv g (θ t)*(e v).1) from by ring,heq]
    have hn : v.1*n.2-n.1*v.2 = v.1^2+v.2^2 := by dsimp [n,originalLeftNormal]; ring
    rw [hn]
    exact mul_pos he hV
  have hGN : fderiv ℝ G (q t) n ≠ 0 := fun h => by simp [h] at hProd
  have hH := hG.const_smul σ
  change HasFDerivAt H _ (q t) at hH
  have hHD : fderiv ℝ H (q t) n = σ * fderiv ℝ G (q t) n := by
    rw [hH.fderiv,hG.fderiv,smul_apply,smul_eq_mul]
  have hHN : fderiv ℝ H (q t) ≠ 0 := by
    intro h
    have hAt := congrArg (fun d : (ℝ × ℝ) →L[ℝ] ℝ => d n) h
    change fderiv ℝ H (q t) n = 0 at hAt
    rw [hHD] at hAt
    cases above <;> simp [σ,hGN] at hAt
  have hH0 : H ∘ q =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hCurve] with l hl
    change σ * ((e (q l)).2 - g (e (q l)).1) = 0
    rw [hl,sub_self,mul_zero]
  have hP := original_contour_orientation_agrees_with_signed_graph u H q t s hu hH.differentiableAt
    ht hQ hU0 hH0 hSign hHN hPos
  change 0 < s * (fderiv ℝ H (q t)) n at hP
  rw [hHD] at hP
  let η : ℝ := if θ a ≤ θ b then 1 else -1
  have hη : |σ*η| = 1 := by cases above <;> by_cases h : θ a ≤ θ b <;> simp [σ,η,h]
  have hTarget : 0 < (σ*η) * (σ * fderiv ℝ G (q t) n) := by
    have hProd' : 0 < η * fderiv ℝ G (q t) n := by
      change (0 < deriv θ t ∧ StrictMonoOn θ (Icc a b)) ∨
        (deriv θ t < 0 ∧ StrictAntiOn θ (Icc a b)) at hMon
      rcases hMon with ⟨hp,hm⟩ | ⟨hn,hm⟩
      · have h := hm ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
        have hf : 0 < fderiv ℝ G (q t) n := by
          apply pos_of_mul_pos_left _ hp.le
          simpa only [mul_comm (deriv θ t)] using hProd
        simpa only [η,ite_eq_left h.le,one_mul] using hf
      · have h := hm ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
        have hf : fderiv ℝ G (q t) n < 0 := by
          by_contra! hh
          exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn.le hh)) hProd
        simpa only [η,ite_eq_right h.not_ge,neg_one_mul,neg_pos] using hf
    cases above <;> simpa [σ] using hProd'
  exact original_sign_value_eq_of_same_positive_test _ _ _ hη hs hTarget hP

end WP.Spectral.RelativeGeodesic
