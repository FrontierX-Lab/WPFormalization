import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalCompactFullLinePlancherel
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralMeasureUniqueness
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The original continuous spectral multiplier paired with a compact
source has the full point and normalized critical Eisenstein expression. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Filter MeasureTheory
open scoped CStarAlgebra MatrixGroups UpperHalfPlane ComplexConjugate ENNReal BigOperators Topology InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

/-- Literal diagonal multiplier Plancherel on every compact original
smooth source, with all actual embedded point projections retained. -/
theorem original_compact_multiplier_plancherel
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification Γ C E)
    (g : Q→ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable Γ g) (hK : HasCompactSupport g)
    (R : V→L[ℂ]V) (hR : IsSelfAdjoint R)
    (hShift : ∀ y : V, ∃ hy : R y∈(laplacian Γ hG).domain,
      laplacian Γ hG ⟨R y,hy⟩+R y=y)
    (q : ℝ→ℝ) (hq : Measurable q) (M : ℝ) (hM : ∀ x, ‖q x‖≤M)
    (f : C(spectrum ℝ R,ℝ))
    (hf : ∀ t : spectrum ℝ R, t.val≠0 → f t=q (realSpectralEnergy t))
    (hf₀ : ∀ t : spectrum ℝ R, t.val=0 → f t=0) :
    let A := laplacian Γ hG
    let v := hg.2.toLp g
    ∃ (B : Set ℝ) (w : B→V), B.Countable ∧
      (∀ x : B, w x∈eigenspace A x ∧ ∀ e∈eigenspace A x, ⟪e,v-w x⟫_ℂ=0) ∧
      (⟪v,(cfcHom hR f) v⟫_ℂ).re =
        (∑' x : B, q x*‖w x‖^2)+
        (1/(4*Real.pi))*∫ r : ℝ, q (criticalSpectralEnergy r)*
          originalCompactEisensteinParameterMass Γ C E g r := by
  dsimp only
  let A := laplacian Γ hG
  let v := hg.2.toLp g
  obtain ⟨ν,B,w,hν,_,hBC,hRes,hPt,hD⟩ :=
    exists_original_compact_full_line_plancherel_measure Γ C hG hArea E hE g hg hK
  let _ : IsFiniteMeasure ν := hν
  have : Countable B := hBC.to_subtype
  have hDiag := diagonal_energy_spectral_multiplier_of_stieltjes A R hR hShift
    (actual_laplacian_has_nonreal_resolvent Γ hG) v ν hRes q hq f hf hf₀
  let P (r : ℝ) := originalCompactEisensteinParameterMass Γ C E g r/(4*Real.pi)
  let m := (volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (P r))
  let mass (x : B) := ENNReal.ofReal (‖w x‖^2)
  let n := Measure.sum (fun x : B => mass x • Measure.dirac x.val)
  change ν=Measure.map criticalSpectralEnergy m+n at hD
  have hInt : Integrable q ν :=
    (integrable_const M).mono' hq.aestronglyMeasurable (ae_of_all _ hM)
  rw [hD] at hInt hDiag
  have hP (r : ℝ) : 0≤P r :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      (by positivity)
  have hPm : Measurable P :=
    ((original_compact_Eisenstein_parameter_mass_regular Γ C hG hArea E hE g hg hK).1.div_const _).measurable
  have hEnergy : Measurable criticalSpectralEnergy :=
    (continuous_const.add (continuous_id.pow 2) : Continuous (fun r : ℝ => 1/4+r^2)).measurable
  refine ⟨B,w,hBC,hPt,?_⟩
  rw [hDiag,integral_add_measure hInt.left_of_add_measure hInt.right_of_add_measure,
    integral_map hEnergy.aemeasurable hq.aestronglyMeasurable]
  change (∫ r, q (criticalSpectralEnergy r) ∂(volume : Measure ℝ).withDensity
    (fun r => ENNReal.ofReal (P r))) + (∫ t,q t ∂n)=_
  rw [integral_withDensity_eq_integral_toReal_smul hPm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    show (∫ t,q t ∂n)=(∑' x : B, q x*‖w x‖^2) from by
      unfold n mass
      rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
      simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]]
  rw [add_comm]
  congr 1
  simp_rw [ENNReal.toReal_ofReal (hP _),smul_eq_mul]
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by dsimp [P]; ring

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
