import Papers.WP.Proof.Geometry.ActualCuspHorocycles

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification

/-- The actual cylinder map from the genuine cyclic cover to the original
surface. It is only claimed to embed on the proved cusp-height domain. -/
def actualCylinderInclusion (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) :
    C(AddCircle q × ℝ, OrbitSurface Γ) where
  toFun p := cuspInclusion Γ γ ((parabolicQuotientHomeomorph P γ q hform).symm p)
  continuous_toFun := (cuspInclusion Γ γ).continuous.comp
    (parabolicQuotientHomeomorph P γ q hform).symm.continuous

/-- A closed height strip in the same actual cusp cylinder, with no
compactness or embeddedness of the full cyclic surface assumed. -/
def actualCuspBand (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (a b : ℝ) :
    Set (OrbitSurface Γ) :=
  actualCylinderInclusion Γ γ P q hform '' (Set.univ ×ˢ Icc a b)

theorem isCompact_actualCuspBand (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (a b : ℝ) : IsCompact (actualCuspBand Γ γ P q hform a b) := by
  let := compactSpace_addCircle_of_ne_zero q hq
  exact (isCompact_univ.prod isCompact_Icc).image
    (actualCylinderInclusion Γ γ P q hform).continuous

theorem actualCylinderInclusion_mem_cuspRegion_iff (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (hequarter : e ≤ 1 / 4)
    (p : AddCircle q × ℝ) (hp : cuspCutHeight q (1 / 4) < p.2) :
    actualCylinderInclusion Γ γ P q hform p ∈ cuspRegion Γ e γ ↔ cuspCutHeight q e < p.2 := by
  let E := parabolicQuotientHomeomorph P γ q hform
  have houter : E.symm p ∈ cyclicCusp γ (1 / 4) := by
    apply (cyclicCusp_coordinate_height P γ q hform hq (1 / 4) (by norm_num) _).mpr
    simpa only [E, Homeomorph.apply_symm_apply, cuspCutHeight] using hp
  change cuspInclusion Γ γ (E.symm p) ∈ cuspRegion Γ e γ ↔ _
  rw [cuspInclusion_mem_cuspRegion_iff Γ γ hγ e hequarter _ houter,
    cyclicCusp_coordinate_height P γ q hform hq e he]
  simp only [E, Homeomorph.apply_symm_apply, cuspCutHeight]

/-- Every closed height strip strictly above the outer quarter-cusp cut is
a genuine compact embedded cylinder band in the original quotient surface. -/
theorem actualCuspBand_isClosedEmbedding (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (a b : ℝ) (ha : cuspCutHeight q (1 / 4) < a) :
    IsClosedEmbedding (fun p : AddCircle q × Icc a b =>
      actualCylinderInclusion Γ γ P q hform (p.1, p.2.val)) := by
  let := compactSpace_addCircle_of_ne_zero q hq
  have hc : Continuous (fun p : AddCircle q × Icc a b =>
      actualCylinderInclusion Γ γ P q hform (p.1, p.2.val)) :=
    (actualCylinderInclusion Γ γ P q hform).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  apply hc.isClosedEmbedding
  intro p r hpr
  let E := parabolicQuotientHomeomorph P γ q hform
  have hmem (t : AddCircle q × Icc a b) : E.symm (t.1, t.2.val) ∈ cyclicCusp γ (1 / 4) := by
    apply (cyclicCusp_coordinate_height P γ q hform hq (1 / 4) (by norm_num) _).mpr
    change cuspCutHeight q (1 / 4) < (E (E.symm (t.1, t.2.val))).2
    rw [E.apply_symm_apply]
    exact ha.trans_le t.2.property.1
  have hh := cuspInclusion_injOn Γ γ hγ.1 hγ.2.1 hγ.2.2 (1 / 4) (by norm_num)
    (hmem p) (hmem r) hpr
  have hp := congrArg E hh
  simp only [E.apply_symm_apply] at hp
  apply Prod.ext
  · exact congrArg (fun t : AddCircle q × ℝ => t.1) hp
  · exact Subtype.ext (congrArg (fun t : AddCircle q × ℝ => t.2) hp)

/-- The actual closed annulus between two true displacement thresholds is
exactly the closed cylinder band, with its two actual horocyclic boundaries. -/
theorem closed_annulus_eq_actualCuspBand (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e E : ℝ) (he : 0 < e) (heE : e < E) (hEquarter : E < 1 / 4) :
    closure (cuspRegion Γ E γ) \ cuspRegion Γ e γ =
      actualCuspBand Γ γ P q hform (cuspCutHeight q E) (cuspCutHeight q e) := by
  have hE : 0 < E := he.trans heE
  rw [show closure (cuspRegion Γ E γ) = closedDisplacementImage Γ γ (2 * E) from
    closure_cuspRegion Γ γ P q hform hq E hE]
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
    have hzheight := (parabolic_closed_displacement_coordinate_height P γ q hform hq E hE z).mp hz
    have hzmax : (cuspCoordinates P z).2 ≤ cuspCutHeight q e := by
      by_contra hn
      apply hnot
      refine ⟨z, ?_, rfl⟩
      exact (displacementRegion_coordinate_height P γ q hform hq e he z).mpr (lt_of_not_ge hn)
    refine ⟨(((cuspCoordinates P z).1 : AddCircle q), (cuspCoordinates P z).2),
      ⟨Set.mem_univ _, hzheight, hzmax⟩, ?_⟩
    change cuspInclusion Γ γ
      ((parabolicQuotientHomeomorph P γ q hform).symm
        ((parabolicQuotientHomeomorph P γ q hform) (OrbitSurface.projection _ z))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  · rintro ⟨r, ⟨_, hrmin, hrmax⟩, rfl⟩
    let H := parabolicQuotientHomeomorph P γ q hform
    obtain ⟨z, hz⟩ := OrbitSurface.projection_surjective _ (H.symm r)
    have hcoord := congrArg H hz
    rw [H.apply_symm_apply] at hcoord
    have hheight : (cuspCoordinates P z).2 = r.2 := congrArg Prod.snd hcoord
    refine ⟨⟨z, ?_, ?_⟩, ?_⟩
    · apply (parabolic_closed_displacement_coordinate_height P γ q hform hq E hE z).mpr
      rwa [hheight]
    · change cuspInclusion Γ γ (OrbitSurface.projection _ z) = _
      rw [hz]
      rfl
    · rw [actualCylinderInclusion_mem_cuspRegion_iff Γ γ hγ P q hform hq e he
        (heE.trans hEquarter).le r ((cuspCutHeight_strictAnti q hq hE hEquarter).trans_le hrmin)]
      exact not_lt_of_ge hrmax

/-- Even when the outer cut is exactly one quarter, the difference of the
two actual cusp regions has compact closure. No outer-boundary injectivity
is needed: the genuine closed strip has compact continuous image. -/
theorem isCompact_closure_cuspRegion_sdiff (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e E : ℝ) (he : 0 < e) (hE : 0 < E) :
    IsCompact (closure (cuspRegion Γ E γ \ cuspRegion Γ e γ)) := by
  have hcompact := isCompact_actualCuspBand Γ γ P q hform hq
    (cuspCutHeight q E) (cuspCutHeight q e)
  apply hcompact.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hcompact.isClosed
  rintro p ⟨⟨z, hz, rfl⟩, hnot⟩
  have hzheight : cuspCutHeight q E < (cuspCoordinates P z).2 :=
    (displacementRegion_coordinate_height P γ q hform hq E hE z).mp hz
  have hzmax : (cuspCoordinates P z).2 ≤ cuspCutHeight q e := by
    by_contra hn
    apply hnot
    exact ⟨z, (displacementRegion_coordinate_height P γ q hform hq e he z).mpr
      (lt_of_not_ge hn), rfl⟩
  refine ⟨(((cuspCoordinates P z).1 : AddCircle q), (cuspCoordinates P z).2),
    ⟨Set.mem_univ _, hzheight.le, hzmax⟩, ?_⟩
  change cuspInclusion Γ γ
    ((parabolicQuotientHomeomorph P γ q hform).symm
      ((parabolicQuotientHomeomorph P γ q hform) (OrbitSurface.projection _ z))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

end WP.Geometry.HyperbolicCusps
