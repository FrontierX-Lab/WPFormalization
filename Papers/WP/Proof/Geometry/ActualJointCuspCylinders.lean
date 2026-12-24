import Papers.WP.Proof.Geometry.ActualIdealCuspClassEquivalence
import Papers.WP.Proof.Geometry.ActualCoreBoundaryComponents

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicCusps

/-- The original cylinder map, restricted to its actual open displacement-height ray. -/
def actualOpenCuspCylinder (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (δ : ℝ) :
    C(AddCircle q × Ioi (cuspCutHeight q δ), OrbitSurface Γ) where
  toFun p := actualCylinderInclusion Γ γ P q hform (p.1, p.2.val)
  continuous_toFun := (actualCylinderInclusion Γ γ P q hform).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem actualOpenCuspCylinder_isOpenEmbedding (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (δ : ℝ) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 4) :
    IsOpenEmbedding (actualOpenCuspCylinder Γ γ P q hform δ) :=
  (cuspInclusion_isOpenEmbedding Γ γ hγ.1 hγ.2.1 hγ.2.2 δ hsmall).comp
    (cyclicCuspProductHomeomorph P γ q hform hq δ hδ).symm.isOpenEmbedding

theorem range_actualOpenCuspCylinder (Γ : Subgroup SL(2, ℝ))
    (γ : Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    range (actualOpenCuspCylinder Γ γ P q hform δ) = cuspRegion Γ δ γ := by
  let E := cyclicCuspProductHomeomorph P γ q hform hq δ hδ
  change range _ = OrbitSurface.projection Γ '' displacementRegion (γ : SL(2, ℝ)) δ
  rw [← cuspInclusion_image Γ γ δ]
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(E.symm a).val, (E.symm a).property, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨E ⟨a, ha⟩, ?_⟩
    change cuspInclusion Γ γ (E.symm (E ⟨a, ha⟩)).val = _
    rw [E.symm_apply_apply]

/-- The signed original period is retained; absolute period is only an explicit chart change. -/
def actualCuspAbsPeriodHomeomorph (q : ℝ) (hq : q ≠ 0) : AddCircle |q| ≃ₜ AddCircle q :=
  AddCircle.homeomorphAddCircle |q| q (abs_ne_zero.mpr hq) hq

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (γ : ActualIdealIndex Γ o F hD → Γ)
    (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
    (hprim : ∀ i, γ i ∈ primitiveParabolics Γ) (hq : ∀ i, q i ≠ 0)
    (hform : ∀ i, inFrame (P i) (γ i) = unipotent (q i) ∨
      inFrame (P i) (γ i) = -unipotent (q i))
    (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
      WP.Geometry.HyperbolicGaussBonnet.kleinAction
        (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 4)
    (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
      ⋃ i : ActualIdealIndex Γ o F hD,
        {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})

/-- Select an original ideal vertex from the original ν-class of this actual cusp. -/
def actualJointCuspIndex (c : ParabolicCuspClass Γ) : ActualIdealIndex Γ o F hD :=
  ((actualIdealNuCuspClassEquiv Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut).symm
    c).out

theorem actualJointCuspIndex_class (c : ParabolicCuspClass Γ) :
    actualIdealParabolicClass Γ o F hD γ hprim
      (actualJointCuspIndex Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut c) = c := by
  let E := actualIdealNuCuspClassEquiv Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut
  change E (Quotient.mk _ (E.symm c).out) = c
  rw [Quotient.out_eq, E.apply_symm_apply]

include hform in
theorem actualJointCuspRegion_eq (c : ParabolicCuspClass Γ) (e : ℝ) :
    cuspRegion Γ e (γ
      (actualJointCuspIndex Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut c)) =
        cuspClassRegionAt Γ e c := by
  exact congrArg (cuspClassRegionAt Γ e)
    (actualJointCuspIndex_class Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut c)

/-- The actual cylinder on the selected original joint frame, with its exact signed period. -/
def actualJointCuspCylinder (c : ParabolicCuspClass Γ) :=
  let i := actualJointCuspIndex Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut c
  actualOpenCuspCylinder Γ (γ i) (P i) (q i) (hform i) δ

theorem actualJointCuspCylinder_isOpenEmbedding (c : ParabolicCuspClass Γ) :
    IsOpenEmbedding
      (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut c) := by
  apply actualOpenCuspCylinder_isOpenEmbedding
  · exact hprim _
  · exact hq _
  · exact hδ
  · exact hsmall

theorem range_actualJointCuspCylinder (c : ParabolicCuspClass Γ) :
    range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut c) =
      cuspClassRegionAt Γ δ c := by
  rw [actualJointCuspCylinder, range_actualOpenCuspCylinder Γ _ _ _ _ (hq _) δ hδ]
  exact actualJointCuspRegion_eq Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut c δ

theorem actualJointCuspCylinders_cover :
    (⋃ c : ParabolicCuspClass Γ,
      range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut c)) =
        (deepParabolicTruncation Γ δ)ᶜ := by
  simp_rw [range_actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut]
  rw [← parabolicThinPart_eq_cuspClassRegions, deepParabolicTruncation, compl_compl]

theorem actualJointCuspCylinders_pairwise :
    Pairwise (fun c d : ParabolicCuspClass Γ => Disjoint
      (range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut c))
      (range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall hcut d))) := by
  simp_rw [range_actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut]
  intro c d hcd
  rcases lt_or_eq_of_le hsmall with hlt | rfl
  · apply (cuspClassQuarterRegions_pairwiseDisjoint Γ hcd).mono
    · exact subset_trans subset_closure
        (closure_cuspClassRegionAt_subset_quarter Γ δ hδ hlt c)
    · exact subset_trans subset_closure
        (closure_cuspClassRegionAt_subset_quarter Γ δ hδ hlt d)
  · exact cuspClassQuarterRegions_pairwiseDisjoint Γ hcd

end WP.Geometry.HyperbolicDirichlet
