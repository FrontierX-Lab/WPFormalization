import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalScatteringReality

/-! Reflection of the literal original scattering matrix at every critical height. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ComplexConjugate Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral
open WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

/-- The pointwise original critical normalization inherits conjugation from
its two genuine right half-plane solutions. -/
theorem original_eisenstein_critical_conj
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) (j : Fin C.count)
    (s : ℂ) (hs : s.re = 1/2) (p : ActualPDE.Surface Γ) :
    conj (E j (conj s) p) = E j s p := by
  by_cases hI : s.im = 0
  · have hS : s = (1/2 : ℂ) := by apply Complex.ext <;> norm_num [hs,hI,Complex.div_re,Complex.div_im]
    rw [hS]
    simpa only [map_div₀, map_one, map_ofNat] using
      original_eisenstein_threshold_conj Γ C j hG E hE hArea p
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let z (n : ℕ) : ℂ := s + (a n : ℂ)
  have hAr (n : ℕ) : (z n).re = 1/2 + a n := by simp [z,Complex.add_re,hs]
  have hAi (n : ℕ) : (z n).im = s.im := by simp [z,Complex.add_im]
  have hALim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hCast : Tendsto (fun n => (a n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp hALim
    rw [Complex.ofReal_zero] at h
    exact h
  have hZ : Tendsto z atTop (𝓝 s) := by
    simpa only [z,add_zero] using tendsto_const_nhds.add hCast
  have hZ' : Tendsto (fun n => conj (z n)) atTop (𝓝 (conj s)) :=
    (Complex.continuous_conj.tendsto s).comp hZ
  have hS' : (conj s).re = 1/2 := (Complex.conj_re s).trans hs
  have hLeft : Tendsto (fun n => conj (E j (conj (z n)) p)) atTop (𝓝 (conj (E j (conj s) p))) :=
    (Complex.continuous_conj.tendsto _).comp
      ((hE.2.2.1 j p (conj s) hS').continuousAt.tendsto.comp hZ')
  have hRight : Tendsto (fun n => E j (z n) p) atTop (𝓝 (E j s p)) :=
    (hE.2.2.1 j p s hs).continuousAt.tendsto.comp hZ
  apply tendsto_nhds_unique hLeft
  refine hRight.congr' (Eventually.of_forall fun n => ?_)
  exact (original_eisenstein_nonreal_right_conj Γ C j hG E hE hArea (z n)
    (by
      rw [hAr]
      have ha : 0 < a n := by dsimp [a]; positivity
      linarith)
    (by rw [hAi]; exact hI) p).symm

/-- Conjugation of the literal height-one integral reflects the original
scattering entries across the real axis at each critical parameter. -/
theorem original_scattering_critical_conj
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) (s : ℂ) (hs : s.re = 1/2)
    (i j : Fin C.count) :
    conj (scatteringMatrix Γ C E (conj s) i j) = scatteringMatrix Γ C E s i j := by
  unfold scatteringMatrix
  rw [map_sub,←integral_conj]
  simp only [original_eisenstein_critical_conj Γ C hG E hE hArea j s hs]
  split_ifs <;> simp

#print axioms original_eisenstein_critical_conj
#print axioms original_scattering_critical_conj

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
