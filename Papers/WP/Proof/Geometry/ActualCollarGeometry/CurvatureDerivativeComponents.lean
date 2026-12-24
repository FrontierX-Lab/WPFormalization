import Papers.WP.Proof.Geometry.ActualCollarGeometry.CurvatureDerivativeProfile

/-! Coordinate components of every successive covariant derivative of
the actual collar curvature, in the physical orthonormal frame. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter
open scoped Topology BigOperators

namespace WP.V5.Spectral.CollarGeometry

open WP.V5.Spectral.CollarInflation

private abbrev FrameIndices (n : ℕ) := Fin n → Fin 2

/-- In the conformal orthonormal frame (F⁻¹∂s,F⁻¹∂θ), the connection
vanishes in direction ∂s and is rotation in direction ∂θ. -/
def collarFrameTurning (direction source target : Fin 2) : ℝ :=
  if direction = 0 then 0
  else if source = 0 then if target = 1 then 1 else 0
  else if target = 0 then -1 else 0

/-- The literal isothermal curvature components in the next covariant
order. The connection acts on each old tensor slot. -/
def physicalCollarCurvatureDerivative (b ell : ℝ) :
    (n : ℕ) → (Fin n → Fin 2) → ℝ → ℝ
  | 0, _, s => physicalCollarCurvature b ell (s : ℂ)
  | n+1, i, s =>
      let J : FrameIndices n := fun k => i k.succ
      (if i 0 = 0 then deriv (physicalCollarCurvatureDerivative b ell n J) s /
        isothermalInflatedDensity b ell s else 0) -
      (isothermalLogJet b ell s / isothermalInflatedDensity b ell s) *
        ∑ k : Fin n, ∑ j : Fin 2, collarFrameTurning (i 0) (J k) j *
          physicalCollarCurvatureDerivative b ell n (Function.update J k j) s

private def profileCurvatureDerivative (b : ℝ) :
    (n : ℕ) → FrameIndices n → (ℝ × ℝ) → ℝ
  | 0, _, p => profileCurvature p.1 p.2
  | n+1, i, p =>
      let J : FrameIndices n := fun k => i k.succ
      (if i 0 = 0 then profileIsothermalDerivative b (profileCurvatureDerivative b n J) p /
        (b*profile p.1) else 0) -
      profileOrthogonalConnection p *
        ∑ k : Fin n, ∑ j : Fin 2, collarFrameTurning (i 0) (J k) j *
          profileCurvatureDerivative b n (Function.update J k j) p

private theorem profileCurvatureDerivative_smooth (b : ℝ) (hb : b ≠ 0) :
    ∀ n (i : FrameIndices n), ContDiff ℝ (⊤ : ℕ∞) (profileCurvatureDerivative b n i) := by
  intro n
  induction n with
  | zero => intro _; exact profileCurvature_smooth
  | succ n ih =>
      intro i
      let J : FrameIndices n := fun k => i k.succ
      have hD : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => b*profile p.1) :=
        contDiff_const.mul (profile_smooth.comp contDiff_fst)
      have hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
          if i 0 = 0 then
            profileIsothermalDerivative b (profileCurvatureDerivative b n J) p /
              (b*profile p.1) else 0) := by
        by_cases hi : i 0 = 0
        · simp only [ite_eq_left hi]
          exact (profileIsothermalDerivative_smooth b _ (ih J)).div hD
            (fun p => mul_ne_zero hb (profile_positive p.1).ne')
        · simp only [ite_eq_right hi]
          exact contDiff_const
      have hSum : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
          ∑ k : Fin n, ∑ j : Fin 2, collarFrameTurning (i 0) (J k) j *
            profileCurvatureDerivative b n (Function.update J k j) p) := by
        apply ContDiff.sum
        intro k _
        apply ContDiff.sum
        intro j _
        exact contDiff_const.mul (ih _)
      exact hF.sub (profileOrthogonalConnection_smooth.mul hSum)

private theorem physical_curvature_derivative_eq_profile (b ell : ℝ) (hb : 0 < b) :
    ∀ n (i : FrameIndices n) (s : ℝ), -(Real.pi/2) < ell*s ∧ ell*s < Real.pi/2 →
      physicalCollarCurvatureDerivative b ell n i s =
        profileCurvatureDerivative b n i (collarProfilePoint b ell s) := by
  intro n
  induction n with
  | zero =>
      intro i s hs
      change physicalCollarCurvature b ell (s:ℂ) = _
      exact actual_inflated_collar_curvature b ell hb (s:ℂ) (by simpa using hs)
  | succ n ih =>
      intro i s hs
      let J : FrameIndices n := fun k => i k.succ
      have hStrip : ∀ᶠ t : ℝ in 𝓝 s, -(Real.pi/2) < ell*t ∧ ell*t < Real.pi/2 :=
        ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
          (isOpen_lt (continuous_const.mul continuous_id) continuous_const)).mem_nhds hs
      have hRead : physicalCollarCurvatureDerivative b ell n J =ᶠ[𝓝 s]
          (fun t => profileCurvatureDerivative b n J (collarProfilePoint b ell t)) :=
        hStrip.mono (fun t ht => ih J t ht)
      have hDeriv := actual_profile_isothermal_derivative b ell s hb.ne' hs
        (profileCurvatureDerivative b n J)
        ((profileCurvatureDerivative_smooth b hb.ne' n J).differentiable (by simp) _)
      have hD := (hDeriv.congr_of_eventuallyEq hRead).deriv
      rw [physicalCollarCurvatureDerivative, profileCurvatureDerivative,
        actual_collar_frame_connection b ell s hb]
      change (if i 0 = 0 then deriv (physicalCollarCurvatureDerivative b ell n J) s /
        isothermalInflatedDensity b ell s else 0) - _ = _
      rw [hD]
      simp_rw [ih _ s hs]
      rfl

private theorem profileCurvatureDerivative_zero_outside (b : ℝ) :
    ∀ n (i : FrameIndices (n+1)) p, (p.1 < 1 ∨ 3 < p.1) →
      profileCurvatureDerivative b (n+1) i p = 0 := by
  intro n
  induction n with
  | zero =>
      intro i p hp
      have hDerivative : profileIsothermalDerivative b
          (profileCurvatureDerivative b 0 (fun k => i k.succ)) p = 0 := by
        unfold profileIsothermalDerivative
        rcases hp with hp | hp
        · have hEventually : profileCurvatureDerivative b 0 (fun k => i k.succ) =ᶠ[𝓝 p]
              (Function.const (ℝ × ℝ) (0:ℝ)) := by
            filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
            exact profileCurvature_flat hq.le _
          rw [hEventually.fderiv_eq, fderiv_const]
          rfl
        · have hEventually : profileCurvatureDerivative b 0 (fun k => i k.succ) =ᶠ[𝓝 p]
              (Function.const (ℝ × ℝ) (-1:ℝ)) := by
            filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
            exact profileCurvature_old hq.le _
          rw [hEventually.fderiv_eq, fderiv_const]
          rfl
      rw [profileCurvatureDerivative]
      dsimp only
      rw [hDerivative]
      simp
  | succ n ih =>
      intro i p hp
      have hOutside : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < 1 ∨ 3 < q.1 :=
        ((isOpen_lt continuous_fst continuous_const).union
          (isOpen_lt continuous_const continuous_fst)).mem_nhds hp
      have hEventually : profileCurvatureDerivative b (n+1) (fun k => i k.succ) =ᶠ[𝓝 p]
          (Function.const (ℝ × ℝ) (0:ℝ)) := hOutside.mono (fun q hq => ih _ q hq)
      have hDerivative : profileIsothermalDerivative b
          (profileCurvatureDerivative b (n+1) (fun k => i k.succ)) p = 0 := by
        unfold profileIsothermalDerivative
        rw [hEventually.fderiv_eq, fderiv_const]
        rfl
      rw [profileCurvatureDerivative]
      dsimp only
      rw [hDerivative]
      simp_rw [ih _ p hp]
      simp

/-- For every derivative order one fixed bound works on the whole
original inflated collar, including both the flat and old ends. -/
theorem actual_inflated_collar_curvature_derivatives_uniform (b : ℝ) (hb : 0 < b) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin n → Fin 2) (ell s : ℝ), 0 < ell →
      -(Real.pi/2) < ell*s ∧ ell*s < Real.pi/2 →
      |physicalCollarCurvatureDerivative b ell n i s| ≤ C := by
  cases n with
  | zero =>
      obtain ⟨C,hC,h⟩ := profileCurvature_uniform
      refine ⟨C,hC,fun i ell s hell hs => ?_⟩
      rw [physical_curvature_derivative_eq_profile b ell hb 0 i s hs]
      exact h _ _ (div_pos (isothermal_old_density_pos ell s hell hs) hb)
        ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  | succ n =>
      let S := Icc (1:ℝ) 3 ×ˢ Icc (-1:ℝ) 1
      have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
      have hBound (i : FrameIndices (n+1)) :
          ∃ B : ℝ, 0 < B ∧ ∀ p ∈ S, |profileCurvatureDerivative b (n+1) i p| ≤ B := by
        obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn
          (profileCurvatureDerivative_smooth b hb.ne' (n+1) i).continuous.continuousOn
        refine ⟨|B|+1,by positivity,fun p hp => ?_⟩
        exact (by simpa only [Real.norm_eq_abs] using hB p hp : _ ≤ B).trans
          ((le_abs_self B).trans (by linarith))
      choose K hK hKBound using hBound
      let C := 1 + ∑ i : FrameIndices (n+1), K i
      have hK0 : 0 ≤ ∑ i : FrameIndices (n+1), K i := Finset.sum_nonneg (fun i _ => (hK i).le)
      refine ⟨C,by dsimp [C]; linarith, fun i ell s _ hs => ?_⟩
      rw [physical_curvature_derivative_eq_profile b ell hb (n+1) i s hs]
      let p := collarProfilePoint b ell s
      by_cases hX : p.1 ∈ Icc (1:ℝ) 3
      · have hp : p ∈ S := ⟨hX,Real.neg_one_le_sin _,Real.sin_le_one _⟩
        have hSingle : K i ≤ ∑ j : FrameIndices (n+1), K j :=
          Finset.single_le_sum (fun j _ => (hK j).le) (Finset.mem_univ i)
        exact (hKBound i p hp).trans (hSingle.trans (by dsimp [C]; linarith))
      · have hOut : p.1 < 1 ∨ 3 < p.1 := by
          simpa only [mem_Icc,not_and_or,not_le] using hX
        rw [profileCurvatureDerivative_zero_outside b n i p hOut,abs_zero]
        dsimp [C]
        linarith

end WP.V5.Spectral.CollarGeometry
