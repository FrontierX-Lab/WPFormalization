import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalCompactSpectralDensity
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactSourceCuspCutoff
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.SpectralCountableComplement
import Papers.WP.Proof.Spectral.ActualCuspSpectrumExclusion

/-! The complete scalar spectral decomposition of an original compact
smooth source consists of the true eigenprojections and its Eisenstein density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ENNReal BigOperators Topology InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ

attribute [local instance] Measure.Subtype.measureSpace

/-- A smooth compact source on the same physical quotient has the exact
full diagonal spectral measure, including all point and continuous mass. -/
theorem exists_original_compact_spectral_decomposition
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (g : Q → ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable Γ g) (hK : HasCompactSupport g) :
    let A := laplacian Γ hG
    let v := hg.2.toLp g
    ∃ (ν : Measure ℝ) (U B : Set ℝ) (w : B→ActualPDE.L2Space Γ),
      IsFiniteMeasure ν ∧ ν.real univ=‖v‖^2 ∧ IsOpen U ∧
      U⊆Ioi (1/4:ℝ) ∧ (Ioi (1/4:ℝ) \ U).Countable ∧ B.Countable ∧
      (∀ z : ℂ, z.im≠0 →
        ⟪v,partialResolvent A z v⟫_ℂ=∫ t : ℝ, ((t:ℂ)-z)⁻¹ ∂ν) ∧
      (∀ x : B, w x∈eigenspace A x ∧ ∀ e∈eigenspace A x, ⟪e,v-w x⟫_ℂ=0) ∧
      ν = Measure.map ((↑) : U→ℝ) ((volume : Measure U).withDensity
          (fun x => ENNReal.ofReal (originalCompactEisensteinEnergyDensity Γ C E g x)))+
        Measure.sum (fun x : B => ENNReal.ofReal (‖w x‖^2) • Measure.dirac x.val) := by
  classical
  dsimp only
  let A := laplacian Γ hG
  let v := hg.2.toLp g
  let _ : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hArea⟩
  obtain ⟨T₀,hY₀,hT₀,hOut,hCut⟩ := exists_compact_source_cusp_cutoff Γ C g hK
  let T := T₀+1
  let Y := max (T+1) (1/(2*Real.sinh (1/4)))+1
  have hT : T₀<T := lt_add_one _
  have hYT : T+1≤Y := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hY : 0<Y := by dsimp only [T] at hYT; linarith
  have hDeep : 1/(2*Real.sinh (1/4))<Y :=
    (le_max_right _ _).trans_lt (lt_add_one _)
  obtain ⟨ν,U,hν,hMass,hNneg,hSupp,hU,hAbove,hExc,hRep,hAm,hDens⟩ :=
    exists_original_compact_spectral_density Γ C hG hArea E hE g hg hY₀ hT₀ hT hYT hY hDeep
      hOut (hCut T hT)
  let _ : IsFiniteMeasure ν := hν
  let B₀ : Set ℝ := {x | 0≤x ∧ x<1/4 ∧ x∈realSpectrum A}
  let B := (Ioi (1/4:ℝ) \ U) ∪ ({1/4} ∪ B₀)
  have hEss := actual_essentialRealSpectrum_subset_quarter_ray Γ hG
  have hLow : B₀.Countable := (countable_isolated_finite_multiplicity_energies A).mono fun x hx => by
    by_contra hn
    have hxEss : x ∈ essentialRealSpectrum A := ⟨hx.2.2,hn⟩
    exact not_le_of_gt hx.2.1 (hEss hxEss)
  have hBC : B.Countable := hExc.union ((countable_singleton _).union hLow)
  have hB0 (x : ℝ) (hx : x∈B) : 0≤x := by
    rcases hx with h | h | h
    · exact (by norm_num : (0:ℝ)≤1/4).trans h.1.le
    · rw [mem_singleton_iff.mp h]
      norm_num
    · exact h.1
  have hDisj : Disjoint U B := Set.disjoint_left.mpr fun x hUX hx => by
    have hhi : 1/4<x := hAbove hUX
    rcases hx with h | h | h
    · exact h.2 hUX
    · exact hhi.ne' (mem_singleton_iff.mp h)
    · exact not_lt_of_ge hhi.le h.2.1
  have hSupp' : ν (realSpectrum A)ᶜ=0 := hSupp
  have hFull : ν (U∪B)ᶜ=0 := by
    have hsub : (U∪B)ᶜ⊆ Iio 0 ∪ (realSpectrum A)ᶜ := by
      intro x hx
      by_cases hLow' : x<0
      · exact Or.inl hLow'
      · by_cases hSpec : x∈realSpectrum A
        · exfalso
          apply hx
          rcases lt_trichotomy x (1/4:ℝ) with h | h | h
          · exact Or.inr (Or.inr (Or.inr ⟨le_of_not_gt hLow',h,hSpec⟩))
          · exact Or.inr (Or.inr (Or.inl (mem_singleton_iff.mpr h)))
          · by_cases hU' : x∈U
            · exact Or.inl hU'
            · exact Or.inr (Or.inl ⟨h,hU'⟩)
        · exact Or.inr hSpec
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hNneg,hSupp',zero_add]))) bot_le
  have hSplit := spectral_measure_decompose_on_countable_complement ν U B hU.measurableSet hBC hDisj hFull
  have hRestrict : ν.restrict U = Measure.map ((↑) : U→ℝ)
      ((volume : Measure U).withDensity (fun x => ENNReal.ofReal (originalCompactEisensteinEnergyDensity Γ C E g x))) := by
    rw [←hDens,map_comap_subtype_coe hU.measurableSet]
  choose w hw hOrth hNorm using (fun x : B => hAm x.val (hB0 x x.property))
  refine ⟨ν,U,B,w,hν,hMass,hU,hAbove,hExc,hBC,hRep,fun x => ⟨hw x,hOrth x⟩,?_⟩
  have he : (fun x : B => ν {x.val} • Measure.dirac x.val)=
      (fun x : B => ENNReal.ofReal (‖w x‖^2) • Measure.dirac x.val) := by
    funext x
    rw [←hNorm x,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hSplit,hRestrict,he]

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
