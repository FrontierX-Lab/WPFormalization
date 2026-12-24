import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticRightIdentification
import Papers.WP.Proof.Spectral.ActualConjugation.PDE
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Complex conjugation preserves the original Eisenstein normalization,
so the actual threshold scattering entries are real. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Filter Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ContDiff ComplexConjugate Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Spectral.ActualConjugation

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (j : Fin C.count)

private theorem conjugate_positive_height_power {y : ℝ} (hy : 0<y) (s : ℂ) :
    conj ((y:ℂ)^(conj s)) = (y:ℂ)^s := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ←Complex.ofReal_log hy.le,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_conj]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The original incoming cutoff has the same conjugation as its incoming
positive physical height power. -/
theorem original_incoming_cusp_wave_conj
    (s : ℂ) (T : ℝ) (p : ActualPDE.Surface Γ) :
    conj (originalIncomingCuspWave Γ C j (conj s) T p) = originalIncomingCuspWave Γ C j s T p := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
  simp only [originalIncomingCuspWave,cuspProfile_projection,cuspProfileUpstairs]
  rw [Function.LeftInverse.map_tsum _ Complex.continuous_conj Complex.continuous_conj Complex.conj_conj]
  congr 1
  funext q
  have hY : 0 < cuspCosetHeight Γ C j q z := UpperHalfPlane.im_pos _
  simp only [incomingCuspRadialProfile,map_mul,Complex.conj_ofReal,conjugate_positive_height_power hY]

/-- Both right nonreal components of the original pointwise Eisenstein
family are exchanged by conjugation of the true normalized smooth solution. -/
theorem original_eisenstein_nonreal_right_conj
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) (s : ℂ) (hs : 1/2<s.re) (hI : s.im≠0)
    (p : ActualPDE.Surface Γ) : conj (E j (conj s) p) = E j s p := by
  let T := C.height j+1
  have hT : C.height j<T := lt_add_one _
  have hs' : 1/2<(conj s).re := by simpa only [Complex.conj_re] using hs
  have hI' : (conj s).im≠0 := by simpa only [Complex.conj_im,neg_ne_zero] using hI
  obtain ⟨hu,huP,huL⟩ := original_eisenstein_nonreal_right_smooth Γ C j hG E hE hArea (conj s) hs' hI' hT
  let v (q : ActualPDE.Surface Γ) := conj (E j (conj s) q)
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ v) UpperHalfPlane.upperHalfPlaneSet := by
    rw [show ActualPDE.zeroExtendedLift Γ v = Complex.conjCLE ∘ ActualPDE.zeroExtendedLift Γ (E j (conj s))
      from zeroExtendedLift_conjugate Γ _]
    exact Complex.conjCLE.contDiff.comp_contDiffOn hu
  have hvP (z : ℍ) : ActualPDE.positiveHyperbolicExpression Γ v z = s*(1-s)*v (OrbitSurface.projection Γ z) := by
    rw [show ActualPDE.positiveHyperbolicExpression Γ v z =
        conj (ActualPDE.positiveHyperbolicExpression Γ (E j (conj s)) z)
      from positiveHyperbolicExpression_conjugate Γ _ z,huP]
    simp only [map_mul,map_sub,map_one,Complex.conj_conj,v]
  have hvL : MemLp (v-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ) := by
    have heq : v-originalIncomingCuspWave Γ C j s T =
        fun q => star ((E j (conj s)-originalIncomingCuspWave Γ C j (conj s) T) q) := by
      funext q
      change _ = conj ((E j (conj s)-originalIncomingCuspWave Γ C j (conj s) T) q)
      simp only [Pi.sub_apply,map_sub,v,original_incoming_cusp_wave_conj]
    rw [heq]
    exact huL.star
  exact (congrFun (original_eisenstein_eq_actual_resolvent_wave Γ C j hG E hE hArea s hs hI hT v hv hvP hvL) p).symm

/-- The original pointwise critical-line analyticity and the actual right
reflection force the Eisenstein value at one half to be real. -/
theorem original_eisenstein_threshold_conj
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) (p : ActualPDE.Surface Γ) :
    conj (E j (1/2) p) = E j (1/2) p := by
  let a (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let z (n : ℕ) : ℂ := 1/2+(a n : ℂ)*(1+Complex.I)
  have ha (n : ℕ) : 0<a n := by dsimp [a]; positivity
  have hAr (n : ℕ) : (z n).re = 1/2+a n := by simp [z,Complex.add_re,Complex.mul_re]
  have hAi (n : ℕ) : (z n).im = a n := by simp [z,Complex.add_im,Complex.mul_im]
  have hALim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hCast : Tendsto (fun n => (a n : ℂ)) atTop (𝓝 (0:ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp hALim
    rw [Complex.ofReal_zero] at h
    exact h.congr' (Eventually.of_forall fun _ => rfl)
  have hZ : Tendsto z atTop (𝓝 (1/2 : ℂ)) := by
    simpa only [z,zero_mul,add_zero] using tendsto_const_nhds.add (hCast.mul_const (1+Complex.I))
  have hZ' : Tendsto (fun n => conj (z n)) atTop (𝓝 (1/2 : ℂ)) := by
    have hReal : conj (1/2 : ℂ) = 1/2 := by
      simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using Complex.conj_ofReal (1/2:ℝ)
    have h := (Complex.continuous_conj.tendsto _).comp hZ
    rw [hReal] at h
    exact h.congr' (Eventually.of_forall fun _ => rfl)
  have hECont := (hE.2.2.1 j p (1/2) (by norm_num [Complex.div_re])).continuousAt
  have hLeft : Tendsto (fun n => conj (E j (conj (z n)) p)) atTop (𝓝 (conj (E j (1/2) p))) :=
    (Complex.continuous_conj.tendsto _).comp (hECont.tendsto.comp hZ')
  have hRight : Tendsto (fun n => E j (z n) p) atTop (𝓝 (E j (1/2) p)) := hECont.tendsto.comp hZ
  apply tendsto_nhds_unique hLeft
  refine hRight.congr' (Eventually.of_forall fun n => ?_)
  exact (original_eisenstein_nonreal_right_conj Γ C j hG E hE hArea (z n)
    (by rw [hAr]; linarith [ha n]) (by rw [hAi]; exact (ha n).ne') p).symm

/-- Each entry of the literal original height-one scattering matrix is
real at the critical threshold. -/
theorem original_scattering_threshold_conj
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) (i : Fin C.count) :
    conj (scatteringMatrix Γ C E (1/2) i j) = scatteringMatrix Γ C E (1/2) i j := by
  unfold scatteringMatrix
  rw [map_sub,←integral_conj]
  simp only [original_eisenstein_threshold_conj Γ C j hG E hE hArea]
  split_ifs <;> simp

/-- For the original critical threshold, symmetry and unitarity imply the
frozen involution identity once the physical entry reality is known. -/
theorem original_scattering_threshold_square_of_symmetric_unitary
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (hS : ∀ i j, scatteringMatrix Γ C E (1/2) i j = scatteringMatrix Γ C E (1/2) j i)
    (hU : scatteringMatrix Γ C E (1/2) ∈ Matrix.unitaryGroup (Fin C.count) ℂ) :
    scatteringMatrix Γ C E (1/2)*scatteringMatrix Γ C E (1/2) = 1 := by
  let M := scatteringMatrix Γ C E (1/2)
  have hStar : star M=M := by
    ext i j
    change conj (M j i)=M i j
    exact (original_scattering_threshold_conj Γ C i hG E hE hArea j).trans (hS j i)
  have h := Matrix.mem_unitaryGroup_iff.mp hU
  change M*star M=1 at h
  rwa [hStar] at h

#print axioms original_eisenstein_nonreal_right_conj
#print axioms original_eisenstein_threshold_conj
#print axioms original_scattering_threshold_conj
#print axioms original_scattering_threshold_square_of_symmetric_unitary

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
