import Papers.WP.Proof.Geometry.ActualJointCuspCylinders
import Mathlib.Topology.LocalAtTarget

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (hq : q ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4)

include hγ hq hδ hsmall in
/-- In the true outer cusp chart, membership in the SAME entire core is the lower
height half-space. Disjoint actual quarter cusps exclude all other primitive cusps. -/
theorem actualCylinderInclusion_mem_core_iff (p : AddCircle q × ℝ)
    (hp : cuspCutHeight q (1 / 4) < p.2) :
    actualCylinderInclusion Γ γ P q hform p ∈ deepParabolicTruncation Γ δ ↔
      p.2 ≤ cuspCutHeight q δ := by
  let c : ParabolicCuspClass Γ := Quotient.mk _ ⟨γ, hγ⟩
  have houter : actualCylinderInclusion Γ γ P q hform p ∈
      cuspClassRegionAt Γ (1 / 4) c :=
    (actualCylinderInclusion_mem_cuspRegion_iff Γ γ hγ P q hform hq
      (1 / 4) (by norm_num) (by norm_num) p hp).mpr hp
  have hown := actualCylinderInclusion_mem_cuspRegion_iff Γ γ hγ P q hform hq
    δ hδ hsmall.le p hp
  constructor
  · intro hc
    by_contra hn
    have hthin : actualCylinderInclusion Γ γ P q hform p ∈ parabolicThinPart Γ δ := by
      rw [parabolicThinPart_eq_cuspClassRegions]
      exact mem_iUnion.mpr ⟨c, hown.mpr (lt_of_not_ge hn)⟩
    exact hc hthin
  · intro hheight hthin
    rw [parabolicThinPart_eq_cuspClassRegions] at hthin
    obtain ⟨d, hd⟩ := mem_iUnion.mp hthin
    have hdouter := closure_cuspClassRegionAt_subset_quarter Γ δ hδ hsmall d
      (subset_closure hd)
    have hdc : d = c := by
      by_contra hn
      exact disjoint_left.mp (cuspClassQuarterRegions_pairwiseDisjoint Γ hn) hdouter houter
    subst d
    exact not_lt_of_ge hheight (hown.mp hd)

/-- The actual inward collar has positive width strictly inside the original quarter chart. -/
def actualInwardCuspWidth : ℝ := (cuspCutHeight q δ - cuspCutHeight q (1 / 4)) / 2

include hq hδ hsmall in
theorem actualInwardCuspWidth_pos : 0 < actualInwardCuspWidth q δ := by
  have hh := cuspCutHeight_strictAnti q hq hδ hsmall
  dsimp [actualInwardCuspWidth]
  linarith

include hq hδ hsmall in
theorem actualInwardCuspWidth_lower :
    cuspCutHeight q (1 / 4) < cuspCutHeight q δ - actualInwardCuspWidth q δ := by
  have hh := cuspCutHeight_strictAnti q hq hδ hsmall
  dsimp [actualInwardCuspWidth]
  linarith

/-- Reflect the true height coordinate around the SAME cut. The target is an open
subset of the actual core preimage inside the genuine original quarter cylinder. -/
def actualInwardCuspCoordinateHomeomorph :
    AddCircle q × Ico (0 : ℝ) (actualInwardCuspWidth q δ) ≃ₜ
      {p : (actualOpenCuspCylinder Γ γ P q hform (1 / 4)) ⁻¹'
          deepParabolicTruncation Γ δ //
        cuspCutHeight q δ - actualInwardCuspWidth q δ < p.val.2.val} where
  toFun p := ⟨⟨(p.1, ⟨cuspCutHeight q δ - p.2.val, by
      change cuspCutHeight q (1 / 4) < cuspCutHeight q δ - p.2.val
      have hw := actualInwardCuspWidth_lower q hq δ hδ hsmall
      linarith [p.2.property.2]⟩), by
      apply (actualCylinderInclusion_mem_core_iff Γ γ hγ P q hform hq δ hδ hsmall _
        (by
          change cuspCutHeight q (1 / 4) < cuspCutHeight q δ - p.2.val
          have hw := actualInwardCuspWidth_lower q hq δ hδ hsmall
          linarith [p.2.property.2])).mpr
      change cuspCutHeight q δ - p.2.val ≤ cuspCutHeight q δ
      linarith [p.2.property.1]⟩, by linarith [p.2.property.2]⟩
  invFun p := (p.val.val.1, ⟨cuspCutHeight q δ - p.val.val.2.val, by
      have hh := (actualCylinderInclusion_mem_core_iff Γ γ hγ P q hform hq δ hδ hsmall
        (p.val.val.1, p.val.val.2.val) p.val.val.2.property).mp p.val.property
      constructor
      · linarith
      · linarith [p.property]⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp
      ring
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The genuine inward collar lands in the same original depth core. -/
def actualCoreInwardCuspCollar :
    C(AddCircle q × Ico (0 : ℝ) (actualInwardCuspWidth q δ), deepParabolicTruncation Γ δ) :=
  ⟨fun p => (deepParabolicTruncation Γ δ).restrictPreimage
      (actualOpenCuspCylinder Γ γ P q hform (1 / 4))
        (actualInwardCuspCoordinateHomeomorph Γ γ hγ P q hform hq δ hδ hsmall p).val,
    ((actualOpenCuspCylinder Γ γ P q hform (1 / 4)).continuous.restrictPreimage).comp
      (continuous_subtype_val.comp
        (actualInwardCuspCoordinateHomeomorph Γ γ hγ P q hform hq δ hδ hsmall).continuous)⟩

theorem actualCoreInwardCuspCollar_isOpenEmbedding :
    IsOpenEmbedding (actualCoreInwardCuspCollar Γ γ hγ P q hform hq δ hδ hsmall) := by
  have hE := (actualOpenCuspCylinder_isOpenEmbedding Γ γ hγ P q hform hq
    (1 / 4) (by norm_num) (by norm_num)).restrictPreimage (deepParabolicTruncation Γ δ)
  have hU : IsOpen
      {p : (actualOpenCuspCylinder Γ γ P q hform (1 / 4)) ⁻¹'
          deepParabolicTruncation Γ δ |
        cuspCutHeight q δ - actualInwardCuspWidth q δ < p.val.2.val} :=
    isOpen_lt continuous_const
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  exact hE.comp (hU.isOpenEmbedding_subtypeVal.comp
    (actualInwardCuspCoordinateHomeomorph Γ γ hγ P q hform hq δ hδ hsmall).isOpenEmbedding)

/-- Literal original signed-cylinder coordinate, with zero at the original cut. -/
@[simp] theorem actualCoreInwardCuspCollar_coe
    (p : AddCircle q × Ico (0 : ℝ) (actualInwardCuspWidth q δ)) :
    (actualCoreInwardCuspCollar Γ γ hγ P q hform hq δ hδ hsmall p).val =
      actualCylinderInclusion Γ γ P q hform (p.1, cuspCutHeight q δ - p.2.val) := rfl

@[simp] theorem actualCoreInwardCuspCollar_zero (x : AddCircle q) :
    (actualCoreInwardCuspCollar Γ γ hγ P q hform hq δ hδ hsmall
      (x, ⟨0, le_rfl, actualInwardCuspWidth_pos q hq δ hδ hsmall⟩)).val =
        actualHorocycle Γ γ P q hform δ x := by
  rw [actualCoreInwardCuspCollar_coe]
  simp only [sub_zero]
  rfl

/-- Every inward collar stays in its original genuine quarter cusp. -/
theorem actualCoreInwardCuspCollar_mem_quarter
    (p : AddCircle q × Ico (0 : ℝ) (actualInwardCuspWidth q δ)) :
    (actualCoreInwardCuspCollar Γ γ hγ P q hform hq δ hδ hsmall p).val ∈
      cuspRegion Γ (1 / 4) γ := by
  rw [actualCoreInwardCuspCollar_coe]
  have hp : cuspCutHeight q (1 / 4) < cuspCutHeight q δ - p.2.val := by
    have hh := actualInwardCuspWidth_lower q hq δ hδ hsmall
    linarith [p.2.property.2]
  exact (actualCylinderInclusion_mem_cuspRegion_iff Γ γ hγ P q hform hq
    (1 / 4) (by norm_num) (by norm_num) _ hp).mpr hp

/-- Its zero layer is the entire original cusp frontier, with the original point map. -/
theorem range_actualCoreInwardCuspCollar_zero :
    range (fun x : AddCircle q =>
      (actualCoreInwardCuspCollar Γ γ hγ P q hform hq δ hδ hsmall
        (x, ⟨0, le_rfl, actualInwardCuspWidth_pos q hq δ hδ hsmall⟩)).val) =
          frontier (cuspRegion Γ δ γ) := by
  simp_rw [actualCoreInwardCuspCollar_zero]
  exact (frontier_cuspRegion Γ γ hγ P q hform hq δ hδ hsmall).symm

/-- Inward collars of different genuine cusp classes are disjoint in the same core. -/
theorem actualCoreInwardCuspCollars_disjoint
    (η : Γ) (hη : η ∈ primitiveParabolics Γ) (Q : SL(2, ℝ)) (r : ℝ)
    (hQ : inFrame Q η = unipotent r ∨ inFrame Q η = -unipotent r) (hr : r ≠ 0)
    (hne : (Quotient.mk (parabolicCuspSetoid Γ) ⟨γ, hγ⟩ : ParabolicCuspClass Γ) ≠
      Quotient.mk (parabolicCuspSetoid Γ) ⟨η, hη⟩) :
    Disjoint (range (actualCoreInwardCuspCollar Γ γ hγ P q hform hq δ hδ hsmall))
      (range (actualCoreInwardCuspCollar Γ η hη Q r hQ hr δ hδ hsmall)) := by
  apply disjoint_left.mpr
  rintro p ⟨a, rfl⟩ ⟨b, hab⟩
  have ha := actualCoreInwardCuspCollar_mem_quarter Γ γ hγ P q hform hq δ hδ hsmall a
  have hb := actualCoreInwardCuspCollar_mem_quarter Γ η hη Q r hQ hr δ hδ hsmall b
  rw [hab] at hb
  exact disjoint_left.mp (cuspClassQuarterRegions_pairwiseDisjoint Γ hne) ha hb

end WP.Geometry.HyperbolicCusps


namespace WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

/-- ONE actual retained-arcs joint supplies all original ν classes, all true cusp
cylinders and inward collars, on the SAME depth core. No atlas or end property is input. -/
theorem exists_actual_joint_cusp_collars
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (depthBound : ℝ) (hBound : 0 < depthBound) :
    ∃ (γ : ActualIdealIndex Γ o F hD → Γ) (P : ActualIdealIndex Γ o F hD → SL(2, ℝ))
      (q : ActualIdealIndex Γ o F hD → ℝ) (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4)
      (hprim : ∀ i, γ i ∈ primitiveParabolics Γ) (hq : ∀ i, q i ≠ 0)
      (hform : ∀ i, inFrame (P i) (γ i) = unipotent (q i) ∨
        inFrame (P i) (γ i) = -unipotent (q i))
      (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
      (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
        ⋃ i : ActualIdealIndex Γ o F hD,
          {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im}),
      δ < depthBound ∧ δ < 1 / 8 ∧ Finite (ParabolicCuspClass Γ) ∧
      Nonempty (ActualIdealNuQuotient Γ hf o F hD ≃ ParabolicCuspClass Γ) ∧
      Nonempty (ConnectedComponents (frontier (deepParabolicTruncation Γ δ)) ≃
        ActualIdealNuQuotient Γ hf o F hD) ∧
      ((⋃ c : ParabolicCuspClass Γ,
        range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
          δ hδ hsmall.le hcut c)) = (deepParabolicTruncation Γ δ)ᶜ) ∧
      Pairwise (fun c d : ParabolicCuspClass Γ => Disjoint
        (range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
          δ hδ hsmall.le hcut c))
        (range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
          δ hδ hsmall.le hcut d))) ∧
      (∀ c : ParabolicCuspClass Γ,
        let i := actualJointCuspIndex Γ hf o F hD γ P q hprim hq hform hpole
          δ hδ hsmall.le hcut c
        IsOpenEmbedding (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
          δ hδ hsmall.le hcut c) ∧
        range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
          δ hδ hsmall.le hcut c) = cuspClassRegionAt Γ δ c ∧
        IsOpenEmbedding (actualCoreInwardCuspCollar Γ (γ i) (hprim i) (P i) (q i)
          (hform i) (hq i) δ hδ hsmall) ∧
        (∀ x : AddCircle (q i),
          (actualCoreInwardCuspCollar Γ (γ i) (hprim i) (P i) (q i) (hform i) (hq i) δ hδ hsmall
            (x, ⟨0, le_rfl, actualInwardCuspWidth_pos (q i) (hq i) δ hδ hsmall⟩)).val =
              actualHorocycle Γ (γ i) (P i) (q i) (hform i) δ x)) := by
  obtain ⟨γ, P, q, δ, hδ, hq, hpole, hδB, hδe, hγ, hcut, _, _, _, _, _⟩ :=
    exists_actual_retained_side_arcs Γ o F hD hf ho depthBound hBound
  have hprim (i) := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho (γ i)).mp (hγ i).1).1
  have hform (i) := (hγ i).2
  have hsmall : δ < 1 / 4 := by linarith
  let E := actualIdealNuCuspClassEquiv Γ hf o F hD γ P q hprim hq hform hpole
    δ hδ hsmall.le hcut
  refine ⟨γ, P, q, δ, hδ, hsmall, hprim, hq, hform, hpole, hcut,
    hδB, hδe, finite_parabolicCuspClass Γ hf, ⟨E⟩,
    ⟨(actualCoreBoundaryComponentsEquiv Γ hf δ hδ hsmall).trans E.symm⟩,
    actualJointCuspCylinders_cover Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall.le hcut,
    actualJointCuspCylinders_pairwise Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall.le hcut, ?_⟩
  intro c
  exact ⟨actualJointCuspCylinder_isOpenEmbedding Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall.le hcut c,
    range_actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall.le hcut c,
    actualCoreInwardCuspCollar_isOpenEmbedding Γ _ (hprim _) _ _ (hform _) (hq _) δ hδ hsmall,
    actualCoreInwardCuspCollar_zero Γ _ (hprim _) _ _ (hform _) (hq _) δ hδ hsmall⟩

end WP.Geometry.HyperbolicDirichlet
