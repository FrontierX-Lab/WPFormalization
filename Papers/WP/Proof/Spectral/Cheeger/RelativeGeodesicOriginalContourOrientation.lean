import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSignedLevelGluing

/-! A smooth signed side selects one orientation on a whole written
regular contour, with the same choice on every original graph chart. -/

noncomputable section
set_option autoImplicit false
open Function Set
open scoped ContDiff Topology

namespace WP.Spectral.RelativeGeodesic

/-- Rotation by a positive quarter turn in the original oriented plane. -/
def originalLeftNormal (v : ℝ × ℝ) : ℝ × ℝ := (-v.2,v.1)

private theorem linear_form_on_original_left_normal_ne_zero
    (L : (ℝ × ℝ) →L[ℝ] ℝ) (hL : L ≠ 0) (v : ℝ × ℝ) (hv : v ≠ 0)
    (hTan : L v = 0) : L (originalLeftNormal v) ≠ 0 := by
  intro hN
  apply hL
  apply ContinuousLinearMap.ext
  intro w
  have hNorm : v.1^2 + v.2^2 ≠ 0 := by
    intro h
    apply hv
    apply Prod.ext <;> change _ = (0 : ℝ) <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  let c := (w.1*v.1 + w.2*v.2)/(v.1^2+v.2^2)
  let d := (w.2*v.1 - w.1*v.2)/(v.1^2+v.2^2)
  have hBasis : w = c • v + d • originalLeftNormal v := by
    apply Prod.ext <;> dsimp [c,d,originalLeftNormal] <;> field_simp [hNorm] <;> ring
  rw [hBasis,map_add,map_smul,map_smul,hTan,hN,smul_zero,smul_zero,zero_add,zero_apply]

private theorem signed_level_deriv_tangent_zero
    (u : ℝ × ℝ → ℝ) (q : ℝ → ℝ × ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u (q t)) (hq : DifferentiableAt ℝ q t)
    (hZero : u ∘ q =ᶠ[𝓝 t] fun _ => 0) :
    fderiv ℝ u (q t) (deriv q t) = 0 := by
  have hD := hu.hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt
  exact ((hD.congr_of_eventuallyEq hZero.symm).deriv.symm.trans (deriv_const t _))

/-- One sign compares the original regular contour parameter with the
boundary orientation picked by the actual regular signed side. -/
theorem original_contour_has_constant_signed_orientation
    (u : ℝ × ℝ → ℝ) (q : ℝ → ℝ × ℝ)
    (hu : ContDiff ℝ 1 u) (hq : ContDiff ℝ 1 q)
    (hZero : ∀ t : ℝ, u (q t) = 0)
    (hReg : ∀ t : ℝ, fderiv ℝ u (q t) ≠ 0)
    (hCurve : ∀ t : ℝ, deriv q t ≠ 0) :
    ∃ sign : ℝ, |sign| = 1 ∧ ∀ t : ℝ,
      0 < sign * fderiv ℝ u (q t) (originalLeftNormal (deriv q t)) := by
  let f (t : ℝ) := fderiv ℝ u (q t) (originalLeftNormal (deriv q t))
  have hNormal : Continuous (fun t : ℝ => originalLeftNormal (deriv q t)) :=
    (continuous_snd.neg.prodMk continuous_fst).comp hq.continuous_deriv_one
  have hf : Continuous f :=
    ((hu.continuous_fderiv one_ne_zero).comp hq.continuous).clm_apply hNormal
  have hNZ (t : ℝ) : f t ≠ 0 :=
    linear_form_on_original_left_normal_ne_zero _ (hReg t) _ (hCurve t)
      (signed_level_deriv_tangent_zero u q t (hu.differentiable one_ne_zero (q t))
        (hq.differentiable one_ne_zero t) (Filter.Eventually.of_forall hZero))
  let P := {t : ℝ | 0 < f t}
  let N := {t : ℝ | f t < 0}
  have hP : IsOpen P := isOpen_lt continuous_const hf
  have hN : IsOpen N := isOpen_lt hf continuous_const
  have hPN : Disjoint P N := by
    refine disjoint_left.mpr fun t hp hn => ?_
    exact (not_lt_of_ge (le_of_lt (show 0 < f t from hp))) (show f t < 0 from hn)
  have hCover : (univ : Set ℝ) ⊆ P ∪ N := by
    intro t _
    exact (hNZ t).lt_or_gt.symm
  rcases isPreconnected_univ.subset_or_subset hP hN hPN hCover with hPos | hNeg
  · refine ⟨1,abs_one,fun t => ?_⟩
    have h : 0 < f t := hPos (mem_univ t)
    simpa only [one_mul] using h
  · refine ⟨-1,by norm_num,fun t => ?_⟩
    have h : f t < 0 := hNeg (mem_univ t)
    simpa only [neg_one_mul,neg_pos] using h

/-- The sign computed from a smooth global signed side agrees with each
local defining equation having the same actual inward side. -/
theorem original_contour_orientation_agrees_with_signed_graph
    (u g : ℝ × ℝ → ℝ) (q : ℝ → ℝ × ℝ) (t sign : ℝ)
    (hu : DifferentiableAt ℝ u (q t)) (hg : DifferentiableAt ℝ g (q t))
    (hq : DifferentiableAt ℝ q t) (hv : deriv q t ≠ 0)
    (hu0 : u ∘ q =ᶠ[𝓝 t] fun _ => 0)
    (hg0 : g ∘ q =ᶠ[𝓝 t] fun _ => 0)
    (hS : ∀ᶠ p in 𝓝 (q t), SignType.sign (u p) = SignType.sign (g p))
    (hReg : fderiv ℝ g (q t) ≠ 0)
    (hPos : 0 < sign * fderiv ℝ u (q t) (originalLeftNormal (deriv q t))) :
    0 < sign * fderiv ℝ g (q t) (originalLeftNormal (deriv q t)) := by
  let v := originalLeftNormal (deriv q t)
  have hU0 : u (q t) = 0 := hu0.self_of_nhds
  have hG0 : g (q t) = 0 := hg0.self_of_nhds
  have hGN : fderiv ℝ g (q t) v ≠ 0 := linear_form_on_original_left_normal_ne_zero _ hReg _ hv
    (signed_level_deriv_tangent_zero g q t hg hq hg0)
  have hSign : sign ≠ 0 := by
    intro h
    simp [h] at hPos
  have hDerU : 0 < fderiv ℝ u (q t) (sign • v) := by
    simpa only [map_smul,smul_eq_mul] using hPos
  have hDerG : 0 ≤ fderiv ℝ g (q t) (sign • v) :=
    signed_level_fderiv_nonneg hu hg hU0 hG0 hS hDerU
  have hGN' : fderiv ℝ g (q t) (sign • v) ≠ 0 := by
    rw [map_smul,smul_eq_mul]
    exact mul_ne_zero hSign hGN
  simpa only [map_smul,smul_eq_mul] using lt_of_le_of_ne hDerG hGN'.symm

end WP.Spectral.RelativeGeodesic
