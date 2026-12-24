import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReflectionFordOrbit
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReflectionCompactPhysicalCell
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalFamily
import Papers.WP.Proof.Geometry.ConjugatedSLGroup

/-! The capped reflected representatives give one compact set of original
physical lifts for all retained quotient points in a compact waist window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCollar
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.SchulzeReflection

private theorem continuous_literal_reflection_scaling : Continuous scaling := by
  have hρ : Continuous rho := (Real.continuous_cosh.comp (continuous_id.div_const 4)).const_mul 2
  let d (s : ℝ) := Real.sqrt (2/rho s)
  have hd : Continuous d := Real.continuous_sqrt.comp
    (continuous_const.div hρ (fun s => (rho_pos s).ne'))
  have hdInv : Continuous (fun s => (d s)⁻¹) := hd.inv₀
    (fun s => (Real.sqrt_pos.mpr (div_pos (by norm_num) (rho_pos s))).ne')
  apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.mpr
  apply continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hd
  · exact continuous_const
  · exact continuous_const
  · exact hdInv

private theorem literal_reflection_normalized_conjugated_group (s : ℝ≥0) :
    conjugatedGroup (sourceGroup s) (scaling (s : ℝ))⁻¹ = normalizedGroup (s : ℝ) := by
  let P := scaling (s : ℝ)
  change conjugatedGroup (twoParabolicSLGroup (rho (s : ℝ))) P⁻¹ = _
  rw [← actual_group_conjugate]
  ext g
  constructor
  · intro hg
    change P⁻¹*g*(P⁻¹)⁻¹ ∈ twoParabolicSLGroup (rho (s : ℝ)) at hg
    refine ⟨P⁻¹*g*(P⁻¹)⁻¹,hg,?_⟩
    change P*(P⁻¹*g*(P⁻¹)⁻¹)*P⁻¹ = g
    group
  · rintro ⟨u,hu,rfl⟩
    change P⁻¹*(P*u*P⁻¹)*(P⁻¹)⁻¹ ∈ twoParabolicSLGroup (rho (s : ℝ))
    rw [show P⁻¹*(P*u*P⁻¹)*(P⁻¹)⁻¹ = u by group]
    exact hu

/-- Exact physical cap inequalities on retained points imply a common
compact set of actual lifts, with the original orbit projection and the
literal moving reflection coordinates. -/
theorem exists_literal_compact_retained_lifts (S : Set ℝ≥0) (hS : IsCompact S) (hS₀ : S.Nonempty)
    (retained : (s : ℝ≥0) → Set (OrbitSurface (sourceGroup s)))
    (Y Q A : ℝ) (hY : 0 < Y) (hQ : 0 < Q) (hA : 0 < A)
    (hCap : ∀ s ∈ S, ∀ z : ℍ,
      OrbitSurface.projection (sourceGroup s) ((scaling (s : ℝ))⁻¹ • z) ∈ retained s →
      z.im ≤ Y ∧ z.im ≤ Q*(z.re^2+z.im^2) ∧
      1-2*radius (s : ℝ) ≤ (1-|z.re|)^2+z.im^2 ∧
      A ≤ ‖((positiveReflectionRepresentative z : ℂ)-1)^2 -
        ((1-2*radius (s : ℝ) : ℝ) : ℂ)‖ / (radius (s : ℝ) * z.im)) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ s ∈ S,
      retained s ⊆ OrbitSurface.projection (sourceGroup s) '' K := by
  let Sr := ((↑) : ℝ≥0 → ℝ) '' S
  have hSr : IsCompact Sr := hS.image continuous_subtype_val
  have hSpos : Sr ⊆ Ici 0 := by
    rintro _ ⟨s,_,rfl⟩
    exact s.property
  obtain ⟨K₀,hK₀,hKread⟩ := exists_uniform_compact_reflection_cell_caps Sr hSr
    (hS₀.image _) hSpos Y Q A hY hQ hA
  let U (p : ℝ≥0 × ℍ) := (scaling (p.1 : ℝ))⁻¹ • p.2
  let K := U '' (S ×ˢ K₀)
  have hU : Continuous U :=
    (continuous_literal_reflection_scaling.comp (continuous_subtype_val.comp continuous_fst)).inv.smul
      continuous_snd
  refine ⟨K,(hS.prod hK₀).image hU,?_⟩
  intro s hs q hq
  obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective (sourceGroup s) q
  let G := sourceGroup s
  let P := scaling (s : ℝ)
  let H := conjugatedGroup G P⁻¹
  letI : DiscreteTopology G := literalNormalSourceFamily.discrete s
  letI : IsCancelSMul G ℍ := literalNormalSourceFamily.free s
  letI : DiscreteTopology H := conjugatedGroup_discrete G P⁻¹
  letI : IsCancelSMul H ℍ := conjugatedGroup_free G P⁻¹
  have hNorm : H = normalizedGroup (s : ℝ) := literal_reflection_normalized_conjugated_group s
  have h1 : parabolicA 2 ∈ H := by
    rw [hNorm]
    exact Subgroup.subset_closure (by simp [normalizedGroup])
  have h2 : parabolicB (lowerParameter (s : ℝ)) ∈ H := by
    rw [hNorm]
    exact Subgroup.subset_closure (by simp [normalizedGroup])
  have hLower : 0 < lowerParameter (s : ℝ) := div_pos (sq_pos_of_pos (rho_pos _)) (by norm_num)
  obtain ⟨g,hBox,hFord⟩ := exists_normalized_reflection_cell_representative H (lowerParameter (s : ℝ))
    hLower h1 h2 (P • x)
  let y := g • (P • x)
  let γ := conjugatedGroupToOriginal G P⁻¹ g
  have hLift : P⁻¹ • y = γ • x := by
    change P⁻¹ • ((g : SL(2, ℝ)) • (P • x)) = (P⁻¹ * (g : SL(2, ℝ)) * (P⁻¹)⁻¹) • x
    rw [inv_inv,mul_smul,mul_smul]
  have hProj : OrbitSurface.projection G (P⁻¹ • y) = OrbitSurface.projection G x := by
    rw [hLift,OrbitSurface.projection_smul]
  obtain ⟨hHeight,hSecond,hCore,hThird⟩ := hCap s hs y (hProj.symm ▸ hq)
  have hRadius : 2/lowerParameter (s : ℝ) = 2*radius (s : ℝ) := by
    unfold lowerParameter radius
    ring
  have hy : y ∈ K₀ := hKread (s : ℝ) ⟨s,hs,rfl⟩ y hBox hHeight
    (by rw [← hRadius]; exact hFord) hSecond hCore hThird
  exact ⟨P⁻¹ • y,⟨(s,y),⟨hs,hy⟩,rfl⟩,hProj⟩

end WP.V5.Spectral.SchulzeExact
