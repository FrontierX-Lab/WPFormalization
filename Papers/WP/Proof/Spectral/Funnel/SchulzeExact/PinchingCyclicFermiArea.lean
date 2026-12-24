import Papers.WP.Proof.Geometry.ActualCyclicCollarH1.ActualCyclicPieceL2

/-! The positive-waist model Hilbert space comes from the genuine cyclic
quotient and its full period-one Fermi cell. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Stage1.FermiCollar WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

def cyclicFullFermiCell : Set (ℝ × ℝ) := univ ×ˢ Ico (0 : ℝ) 1

private theorem measurableSet_cyclicFullFermiCell : MeasurableSet cyclicFullFermiCell :=
  MeasurableSet.univ.prod measurableSet_Ico

/-- Every original cyclic surface point has a unique representative in
the full Fermi cell, with the genuine physical quotient area. -/
theorem actual_cyclic_full_fermi_cell (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|)
    [DiscreteTopology (Subgroup.zpowers A)] [IsCancelSMul (Subgroup.zpowers A) ℍ] :
    let q := OrbitSurface.projection (Subgroup.zpowers A) ∘ (axialFermiChart A hA).symm
    InjOn q cyclicFullFermiCell ∧ q '' cyclicFullFermiCell = univ ∧
      MeasurePreserving q ((physicalFermiArea (translationLength A)).restrict cyclicFullFermiCell)
        (OrbitSurface.area (Subgroup.zpowers A)) := by
  let Γ := Subgroup.zpowers A
  let e := (axialFermiChart A hA).symm
  let C := cyclicFullFermiCell
  let P := OrbitSurface.projection Γ
  let L := e '' C
  have hL : MeasurableSet L :=
    e.measurableEmbedding.measurableSet_image.mpr measurableSet_cyclicFullFermiCell
  have hInj : InjOn P L := by
    intro z hz w hw heq
    obtain ⟨p,hp,rfl⟩ := hz
    obtain ⟨q,hq,rfl⟩ := hw
    let a := min p.1 q.1 - 1
    let b := max p.1 q.1 + 1
    have hpa : a < p.1 := by dsimp only [a]; linarith only [min_le_left p.1 q.1]
    have hqa : a < q.1 := by dsimp only [a]; linarith only [min_le_right p.1 q.1]
    have hpb : p.1 < b := by dsimp only [b]; linarith only [le_max_left p.1 q.1]
    have hqb : q.1 < b := by dsimp only [b]; linarith only [le_max_right p.1 q.1]
    exact axialFermiPeriodCell_projection_injective A hA a b
      ⟨p,⟨⟨hpa,hpb⟩,hp.2⟩,rfl⟩ ⟨q,⟨⟨hqa,hqb⟩,hq.2⟩,rfl⟩ heq
  have hImage : P '' L = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ y
    let t := axialFermiChart A hA z
    let n := Int.floor t.2
    let r := (t.1,Int.fract t.2)
    have hr : r ∈ C := ⟨mem_univ _,Int.fract_nonneg _,Int.fract_lt_one _⟩
    let g : Γ := ⟨A ^ (-n),⟨-n,rfl⟩⟩
    have heq : e r = g • z := by
      apply (axialFermiChart A hA).injective
      rw [show axialFermiChart A hA (e r) = r from (axialFermiChart A hA).apply_symm_apply r]
      change r = axialFermiChart A hA (A ^ (-n) • z)
      rw [axialFermiChart_zpow]
      exact Prod.ext rfl (by simp only [r,t,n,Int.fract,Int.cast_neg,sub_eq_add_neg])
    refine ⟨e r,⟨r,hr,rfl⟩,?_⟩
    exact (OrbitSurface.projection_eq_iff Γ _ _).mpr ⟨g⁻¹,by rw [heq,inv_smul_smul]⟩
  have hP := OrbitSurface.measurePreserving_projection_area_restrict Γ hL hInj
  have hE := axialFermiChart_symm_measurePreserving A hA
  have hMap := e.measurableEmbedding.restrict_map (physicalFermiArea (translationLength A)) L
  rw [hE.map_eq,show e ⁻¹' L = C from Set.preimage_image_eq C e.injective] at hMap
  have hMeas : Measurable (P ∘ e) := (OrbitSurface.measurable_projection Γ).comp hE.measurable
  change InjOn (P ∘ e) C ∧ (P ∘ e) '' C = univ ∧ _
  refine ⟨hInj.comp e.injective.injOn (mapsTo_image e C),by rw [image_comp,hImage],hMeas,?_⟩
  rw [← Measure.map_map (OrbitSurface.measurable_projection Γ) hE.measurable,← hMap,hP.map_eq,
    hImage,Measure.restrict_univ]

end WP.V5.Spectral.SchulzeExact
