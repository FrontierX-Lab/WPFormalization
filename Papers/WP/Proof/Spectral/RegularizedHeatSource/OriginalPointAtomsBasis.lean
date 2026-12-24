import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalPointSpectralBasis
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalCompactFullLinePlancherel
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralMeasureUniqueness
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralEnergyAtoms

/-! The compact-source point measure is the fixed original eigenbasis
counting measure, with squared coefficients at every original eigenmode. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped CStarAlgebra MatrixGroups UpperHalfPlane InnerProductSpace ENNReal Topology

namespace WP.V5.Stage1.RegularizedHeat

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open ActualOperator PartialSpectral

/-- The transported continuous Eisenstein measure has no energy atom,
including at the threshold of the quadratic parametrization. -/
theorem critical_energy_withDensity_singleton_zero (d : ℝ→ℝ≥0∞) (x : ℝ) :
    Measure.map criticalSpectralEnergy (volume.withDensity d) {x}=0 := by
  have hE : Measurable criticalSpectralEnergy :=
    (continuous_const.add (continuous_id.pow 2) : Continuous (fun r : ℝ => 1/4+r^2)).measurable
  rw [Measure.map_apply hE (measurableSet_singleton x)]
  apply withDensity_absolutelyContinuous volume d
  have hSub : criticalSpectralEnergy ⁻¹' {x} ⊆ {Real.sqrt (x-1/4),-Real.sqrt (x-1/4)} := by
    intro r hr
    have he : 1/4+r^2=x := mem_singleton_iff.mp hr
    have hSq : r^2=x-1/4 := by linarith
    have h2 : 0≤x-1/4 := hSq ▸ sq_nonneg r
    have hR : r^2=(Real.sqrt (x-1/4))^2 := hSq.trans (Real.sq_sqrt h2).symm
    simpa only [mem_insert_iff,mem_singleton_iff] using sq_eq_sq_iff_eq_or_eq_neg.mp hR
  apply measure_mono_null hSub
  simpa using ((countable_singleton _).insert _).measure_zero volume

private theorem sum_atoms_at_singleton {B : Set ℝ} (m : B→ℝ≥0∞) (x : ℝ) [Decidable (x∈B)] :
    Measure.sum (fun y : B => m y • Measure.dirac y.val) {x} =
      if hx : x∈B then m ⟨x,hx⟩ else 0 := by
  classical
  rw [Measure.sum_apply _ (measurableSet_singleton x)]
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton x)]
  split_ifs with hx
  · rw [tsum_eq_single ⟨x,hx⟩]
    · simp
    · intro y hy
      have hne : y.val≠x := fun h => hy (Subtype.ext h)
      simp [hne]
  · have hEq : (fun y : B => m y*({x} : Set ℝ).indicator 1 y.val) = (fun _ => 0) := by
      funext y
      have hne : y.val≠x := fun h => hx (h ▸ y.property)
      simp [hne]
    rw [hEq,tsum_zero]

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : GraphSingleValued (closedDifferentialGraph Γ))
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

local notation "V" => ActualPDE.L2Space Γ
local notation "A" => laplacian Γ hG

/-- The fixed original basis reads the entire point contribution of the
actual scalar Stieltjes measure. The continuous part is literally the
same quadratic pushforward as in original compact Plancherel. -/
theorem original_scalar_atoms_eq_point_basis
    (R : V→L[ℂ]V) (hR : IsSelfAdjoint R)
    (hShift : ∀ y : V, ∃ hy : R y∈(A).domain, A ⟨R y,hy⟩+R y=y)
    (hInv : ∀ v : (A).domain, R (A v+(v:V))=(v:V))
    (hRS : spectrum ℝ R ⊆ Icc 0 1) (v : V)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hC : ∀ z : ℂ, z.im≠0 →
      ⟪v,partialResolvent A z v⟫_ℂ=∫ x, ((x:ℂ)-z)⁻¹ ∂ν)
    (d : ℝ→ℝ≥0∞) (B : Set ℝ) (m : B→ℝ≥0∞)
    (hν : ν=Measure.map criticalSpectralEnergy (volume.withDensity d)+
      Measure.sum (fun x : B => m x • Measure.dirac x.val)) :
    ν=Measure.map criticalSpectralEnergy (volume.withDensity d)+
      Measure.sum (fun z : OriginalPointMode Γ hG =>
        ENNReal.ofReal (‖⟪originalPointModeVector Γ hG z,v⟫_ℂ‖^2) • Measure.dirac z.1.val) := by
  classical
  obtain ⟨ν',hν',_,hNeg,_,hRes,hAtoms⟩ :=
    exists_diagonal_energy_spectral_measure_with_atoms A R hR hShift hInv hRS v
  let _ : IsFiniteMeasure ν' := hν'
  have hEq := scalar_energy_measure_eq_of_stieltjes ν ν' fun z hz =>
    (hC z hz).symm.trans (hRes z hz (actual_laplacian_has_nonreal_resolvent Γ hG z hz))
  have hAtom (x : ℝ) : ν {x} = if hx : x∈B then m ⟨x,hx⟩ else 0 := by
    rw [congrArg (fun σ : Measure ℝ => σ {x}) hν,Measure.add_apply,
      critical_energy_withDensity_singleton_zero,zero_add,sum_atoms_at_singleton]
  have hZero (x : ℝ) (hx : ¬IsEigenvalue A x) : ν {x}=0 := by
    by_cases hneg : x<0
    · rw [hEq]
      exact measure_mono_null (singleton_subset_iff.mpr hneg) hNeg
    · obtain ⟨w,hw,_,he⟩ := hAtoms x (le_of_not_gt hneg)
      have hbot : eigenspace A x=⊥ := not_not.mp hx
      have hz : w=0 := by simpa [hbot] using hw
      rw [hEq]
      have hh := congrArg ENNReal.ofReal he
      simpa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),hz] using hh
  have hPoint (x : OriginalPointEnergy Γ hG) : ν {x.val} =
      ∑ i, ENNReal.ofReal (‖⟪originalPointModeVector Γ hG ⟨x,i⟩,v⟫_ℂ‖^2) := by
    obtain ⟨w,hw,hOrth,he⟩ := hAtoms x.val (original_point_energy_nonnegative Γ hG x)
    let w' : eigenspace A x.val := ⟨w,hw⟩
    let e := originalPointEnergyBasis Γ hG x
    have hRow (i : Fin (Module.finrank ℂ (eigenspace A x.val))) :
        ⟪originalPointModeVector Γ hG ⟨x,i⟩,v⟫_ℂ=⟪e i,w'⟫_ℂ := by
      have h := hOrth (e i).val (e i).property
      rw [inner_sub_right,sub_eq_zero] at h
      exact h
    simp only [hRow,←ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),e.sum_sq_norm_inner_right]
    rw [hEq]
    change ν' {x.val}=ENNReal.ofReal (‖w‖^2)
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal he
  rw [hν]
  congr 1
  ext S hS
  rw [Measure.sum_apply _ hS,Measure.sum_apply _ hS,ENNReal.tsum_sigma']
  let f (x : ℝ) := if x∈S then ν {x} else 0
  have hL : (∑' x : B, (m x • Measure.dirac x.val) S)=∑' x : B,f x.val := by
    congr 1
    funext x
    have h := hAtom x.val
    simp only [dite_eq_left x.property] at h
    by_cases hx : x.val∈S <;> simp [f,hx,h,Measure.dirac_apply' _ hS]
  have hR' : (∑' x : OriginalPointEnergy Γ hG,
      ∑' i : Fin (Module.finrank ℂ (eigenspace A x.val)),
        (ENNReal.ofReal (‖⟪originalPointModeVector Γ hG ⟨x,i⟩,v⟫_ℂ‖^2) •
          Measure.dirac x.val) S)=∑' x : OriginalPointEnergy Γ hG,f x.val := by
    congr 1
    funext x
    by_cases hx : x.val∈S <;> simp [f,hx,hPoint x,Measure.dirac_apply' _ hS]
  rw [hL,hR']
  let X : Set ℝ := {x | IsEigenvalue A x}
  change (∑' x : B, f x.val)=(∑' x : X, f x.val)
  rw [tsum_subtype,tsum_subtype]
  congr 1
  funext x
  by_cases hx : x∈B
  · by_cases he : IsEigenvalue A x
    · simp [hx,X,he]
    · have hz := hZero x he
      simp [hx,X,he,f,hz]
  · have h : ν {x}=0 := by simpa only [dite_eq_right hx] using hAtom x
    rw [indicator_of_notMem hx]
    by_cases hxX : x∈X
    · rw [indicator_of_mem hxX]
      simp [f,h]
    · rw [indicator_of_notMem hxX]

end WP.V5.Stage1.RegularizedHeat
