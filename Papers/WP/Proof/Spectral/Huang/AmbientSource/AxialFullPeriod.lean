import Papers.WP.Proof.Geometry.ActualCyclicCollarH1.ActualCyclicPieceL2

/-! The full signed Fermi strip with one genuine angular period is an
exact measure-theoretic fundamental domain for the cyclic quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.AmbientSpectral

open WP.Geometry.HyperbolicModel Axial Axial.Classification
open WP.V5.Stage1.FermiCollar
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

/-- One full axial period, including both half-collars. -/
def fullAxialPeriod : Set (ℝ × ℝ) := univ ×ˢ Ico 0 1

variable (A : SL(2,ℝ)) (hA : 2 < |Matrix.trace A.val|)

/-- The literal cyclic quotient map from the normalized Fermi coordinates. -/
def axialCyclicProjection (p : ℝ × ℝ) : OrbitSurface (Subgroup.zpowers A) :=
  OrbitSurface.projection (Subgroup.zpowers A) ((axialFermiChart A hA).symm p)

theorem axialCyclicProjection_surjOn : SurjOn (axialCyclicProjection A hA) fullAxialPeriod univ := by
  intro x _
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers A) x
  let p := axialFermiChart A hA z
  let n := Int.floor p.2
  let q := (p.1,Int.fract p.2)
  have hq : q ∈ fullAxialPeriod := ⟨mem_univ _,Int.fract_nonneg _,Int.fract_lt_one _⟩
  refine ⟨q,hq,?_⟩
  let g : Subgroup.zpowers A := ⟨A ^ (-n),Subgroup.zpow_mem_zpowers _ _⟩
  have hz : (axialFermiChart A hA).symm q = (g : SL(2,ℝ)) • z := by
    apply (axialFermiChart A hA).injective
    rw [Homeomorph.apply_symm_apply]
    change (p.1,Int.fract p.2) = axialFermiChart A hA (A ^ (-n) • z)
    rw [axialFermiChart_zpow,Int.cast_neg]
    rfl
  unfold axialCyclicProjection
  rw [hz]
  exact OrbitSurface.projection_smul (Subgroup.zpowers A) g z

theorem axialCyclicProjection_injOn : InjOn (axialCyclicProjection A hA) fullAxialPeriod := by
  intro p hp q hq hpq
  let lo := min p.1 q.1 - 1
  let hi := max p.1 q.1 + 1
  have hp' : (axialFermiChart A hA).symm p ∈ axialFermiPeriodCell A hA lo hi := by
    exact ⟨p,⟨⟨by dsimp [lo]; linarith only [min_le_left p.1 q.1],
      by dsimp [hi]; linarith only [le_max_left p.1 q.1]⟩,hp.2⟩,rfl⟩
  have hq' : (axialFermiChart A hA).symm q ∈ axialFermiPeriodCell A hA lo hi := by
    exact ⟨q,⟨⟨by dsimp [lo]; linarith only [min_le_right p.1 q.1],
      by dsimp [hi]; linarith only [le_max_right p.1 q.1]⟩,hq.2⟩,rfl⟩
  exact (axialFermiChart A hA).symm.injective
    (axialFermiPeriodCell_projection_injective A hA lo hi hp' hq' hpq)

/-- The untruncated cyclic orbital row is integrated over the literal
quotient area, which is exactly the Fermi measure on this entire period. -/
theorem axialFullPeriod_measurePreserving
    [DiscreteTopology (Subgroup.zpowers A)] [IsCancelSMul (Subgroup.zpowers A) ℍ] :
    MeasurePreserving (axialCyclicProjection A hA)
      ((physicalFermiArea (translationLength A)).restrict fullAxialPeriod)
      (OrbitSurface.area (Subgroup.zpowers A)) := by
  let e := (axialFermiChart A hA).symm
  let π := OrbitSurface.projection (Subgroup.zpowers A)
  let φ := axialCyclicProjection A hA
  let μ := physicalFermiArea (translationLength A)
  let S := fullAxialPeriod
  have hφ : Measurable φ := (OrbitSurface.measurable_projection _).comp e.continuous.measurable
  refine ⟨hφ,?_⟩
  apply Measure.ext
  intro T hT
  rw [Measure.map_apply hφ hT,Measure.restrict_apply (hφ hT)]
  let U := φ ⁻¹' T ∩ S
  have hU : MeasurableSet U := (hφ hT).inter (MeasurableSet.univ.prod measurableSet_Ico)
  have hImg : MeasurableSet (e '' U) := e.measurableEmbedding.measurableSet_image.mpr hU
  have hInj : InjOn π (e '' U) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hpq
    exact congrArg e (axialCyclicProjection_injOn A hA hp.2 hq.2 hpq)
  have hImage : π '' (e '' U) = T := by
    rw [image_image]
    change φ '' U = T
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz.1
    · intro hx
      obtain ⟨z,hz,hφz⟩ := axialCyclicProjection_surjOn A hA (mem_univ x)
      refine ⟨z,⟨?_,hz⟩,hφz⟩
      change axialCyclicProjection A hA z ∈ T
      rwa [hφz]
  have hLift := (axialFermiChart_symm_measurePreserving A hA).measure_preimage hImg.nullMeasurableSet
  change μ (e ⁻¹' (e '' U)) = volume (e '' U) at hLift
  rw [preimage_image_eq U e.injective] at hLift
  have hArea := OrbitSurface.area_image (Subgroup.zpowers A) hImg hInj
  rw [hImage] at hArea
  exact hLift.trans hArea.symm

end WP.V5.AmbientSpectral
