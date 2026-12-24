import Papers.WP.Proof.Local.ConformalWitness.CuspPuncturedDisk.AnalyticCoordinate
import Papers.WP.Proof.Geometry.CuspClassDeformations

noncomputable section
open Set Complex Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk

/-- WHOLE image of the fixed original cusp-disk inclusion. -/
theorem range_cuspDiskInclusion (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) :
    Set.range (cuspDiskInclusion Γ γ P q hform hq e he) = cuspRegion Γ e γ := by
  change Set.range (cuspDiskInclusion Γ γ P q hform hq e he) =
    OrbitSurface.projection Γ '' displacementRegion γ e
  rw [← cuspInclusion_image Γ γ e]
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨((cyclicCuspDiskHomeomorph P γ q hform hq e he).symm w).val,
      ((cyclicCuspDiskHomeomorph P γ q hform hq e he).symm w).property, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨cyclicCuspDiskHomeomorph P γ q hform hq e he ⟨u, hu⟩, ?_⟩
    change cuspInclusion Γ γ (((cyclicCuspDiskHomeomorph P γ q hform hq e he).symm
      ((cyclicCuspDiskHomeomorph P γ q hform hq e he) _)).val) = _
    rw [Homeomorph.symm_apply_apply]

/-- Changing the cutoff does NOT change the actual point parameterized by
any common complex coordinate. The frame/period and original Q are fixed. -/
theorem cuspDiskInclusion_depth_compatible (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e d : ℝ) (he : 0 < e) (hd : 0 < d)
    (v : ℂ) (hv : v ≠ 0 ∧ ‖v‖ < cuspDiskRadius e)
    (hv' : v ≠ 0 ∧ ‖v‖ < cuspDiskRadius d) :
    cuspDiskInclusion Γ γ P q hform hq e he ⟨v, hv⟩ =
      cuspDiskInclusion Γ γ P q hform hq d hd ⟨v, hv'⟩ := by
  apply congrArg (cuspInclusion Γ γ)
  apply (parabolicDiskHomeomorph P γ q hform hq).injective
  apply Subtype.ext
  change ((cyclicCuspDiskHomeomorph P γ q hform hq e he)
    ((cyclicCuspDiskHomeomorph P γ q hform hq e he).symm ⟨v, hv⟩)).val =
    ((cyclicCuspDiskHomeomorph P γ q hform hq d hd)
      ((cyclicCuspDiskHomeomorph P γ q hform hq d hd).symm ⟨v, hv'⟩)).val
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [IsCancelSMul Γ ℍ] in
/-- The countable ORIGINAL conjugacy/inversion cusp classes, not a selected
finite label family. No finite-area or finite-generation hypothesis. -/
theorem countable_original_cusp_classes : Countable (ParabolicCuspClass Γ) := by
  change Countable (Quotient (parabolicCuspSetoid Γ))
  infer_instance

/-- The fixed chart for each ORIGINAL class uses its EXISTING single frame
and signed shift; it is not selected from another existential family. -/
def classDiskMap (e : ℝ) (he : 0 < e) (c : ParabolicCuspClass Γ) :
    C(PuncturedDisk (cuspDiskRadius e), OrbitSurface Γ) :=
  cuspDiskInclusion Γ (cuspClassPrimitive Γ c).val (cuspClassFrame Γ c)
    (cuspClassShift Γ c) (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e he

theorem range_classDiskMap (e : ℝ) (he : 0 < e) (c : ParabolicCuspClass Γ) :
    Set.range (classDiskMap Γ e he c) = cuspClassRegionAt Γ e c := by
  rw [cuspClassRegionAt_representative]
  exact range_cuspDiskInclusion _ _ _ _ _ _ _ _

theorem classDiskMap_isOpenEmbedding (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1/4)
    (c : ParabolicCuspClass Γ) : IsOpenEmbedding (classDiskMap Γ e he c) :=
  cuspDiskInclusion_isOpenEmbedding Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property.1 (cuspClassPrimitive Γ c).property.2.1
    (cuspClassPrimitive Γ c).property.2.2 (cuspClassFrame Γ c)
    (cuspClassShift Γ c) (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e he hesmall

/-- Distinct actual class charts have disjoint entire CLOSED inner tails. -/
theorem classDiskMap_closed_ranges_disjoint (e : ℝ) (he : 0 < e) (hesmall : e < 1/4) :
    Pairwise (fun c d : ParabolicCuspClass Γ =>
      Disjoint (closure (Set.range (classDiskMap Γ e he c)))
        (closure (Set.range (classDiskMap Γ e he d)))) := by
  simpa only [range_classDiskMap] using cuspClassClosedTails_pairwiseDisjoint Γ e he hesmall

theorem classDiskMap_depth_compatible (e d : ℝ) (he : 0 < e) (hd : 0 < d)
    (c : ParabolicCuspClass Γ) (v : ℂ)
    (hv : v ≠ 0 ∧ ‖v‖ < cuspDiskRadius e) (hv' : v ≠ 0 ∧ ‖v‖ < cuspDiskRadius d) :
    classDiskMap Γ e he c ⟨v, hv⟩ = classDiskMap Γ d hd c ⟨v, hv'⟩ :=
  cuspDiskInclusion_depth_compatible Γ (cuspClassPrimitive Γ c).val (cuspClassFrame Γ c)
    (cuspClassShift Γ c) (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c)
    e d he hd v hv hv'

end WP.V5.Local.ConformalWitness.CuspDiskFamily
