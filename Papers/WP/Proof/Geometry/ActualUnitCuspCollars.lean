import Papers.WP.Proof.Geometry.ActualClosedCuspTails
import Papers.WP.Proof.Geometry.ActualJointCuspCylinders
import Papers.WP.Proof.Geometry.ActualUnitCuspOldWindow

/-! The unit horocycles in Appendix Sᵃ on the original complete quotient.
The wider open horoball leaves the whole length-one boundary inside an
embedded cusp chart, also on infinite-area surfaces. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Function MeasureTheory Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Spectral.ActualFilledNormal (unitCuspCut unitCuspCut_pos actual_unit_cusp_region_eq_cut)

namespace WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (P : SL(2, ℝ))
  (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)

/-- Logarithmic depth vanishes exactly at the original length-one cut. -/
theorem unit_cusp_cutHeight : cuspCutHeight 1 unitCuspCut = 0 := by
  norm_num [cuspCutHeight, unitCuspCut, Real.sinh_arsinh]

private theorem cylinder_apply_framed (z : ℍ) :
    actualCylinderInclusion Γ γ P 1 hForm ((z.re : AddCircle (1 : ℝ)), Real.log z.im) =
      OrbitSurface.projection Γ (P • z) := by
  let E := parabolicQuotientHomeomorph P γ 1 hForm
  have he : E (OrbitSurface.projection _ (P • z)) = ((z.re : AddCircle (1 : ℝ)), Real.log z.im) := by
    simp [E, cuspCoordinates, horizontalCoordinates]
  change cuspInclusion Γ γ (E.symm _) = _
  rw [← he, E.symm_apply_apply, cuspInclusion_projection]

/-- Choose the unique representative in a half-open period; the chart itself
has the circle topology inherited from the genuine cyclic quotient. -/
private theorem exists_wide_strip_lift (p : AddCircle (1 : ℝ) × ℝ)
    (hp : Real.log (1 / 2) < p.2) :
    ∃ z ∈ horoballStrip 1 (1 / 2), ((z.re : AddCircle (1 : ℝ)), Real.log z.im) = p := by
  let x := AddCircle.equivIco (1 : ℝ) 0 p.1
  let z : ℍ := ⟨⟨x.val, Real.exp p.2⟩, Real.exp_pos _⟩
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · change x.val ∈ Ico (0 : ℝ) 1
    simpa only [abs_one, zero_add] using x.property
  · change (1 / 2 : ℝ) < Real.exp p.2
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    exact Real.exp_lt_exp.mpr hp
  · apply Prod.ext
    · exact AddCircle.coe_equivIco
    · exact Real.log_exp p.2

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem wide_cylinder_open_embedding (hγ : γ ∈ primitiveParabolics Γ)
    (b : ℝ) (hb : Real.log (1 / 2) ≤ b) :
    IsOpenEmbedding (fun p : AddCircle (1 : ℝ) × Ioi b =>
      actualCylinderInclusion Γ γ P 1 hForm (p.1, p.2.val)) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (actualCylinderInclusion Γ γ P 1 hForm).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · intro p q hEq
    obtain ⟨z, hz, hp⟩ := exists_wide_strip_lift (p.1, p.2.val) (hb.trans_lt p.2.property)
    obtain ⟨w, hw, hq⟩ := exists_wide_strip_lift (q.1, q.2.val) (hb.trans_lt q.2.property)
    have hproj : OrbitSurface.projection Γ (P • z) = OrbitSurface.projection Γ (P • w) := by
      rw [← cylinder_apply_framed Γ γ P hForm z, ← cylinder_apply_framed Γ γ P hForm w,
        hp, hq]
      exact hEq
    have he := actual_wide_cusp_period_injective Γ P γ hγ hForm (1 / 2) le_rfl
      ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ hproj
    have hzw := (isometry_smul ℍ P).injective he
    rw [hzw] at hp
    have hpq := hp.symm.trans hq
    exact Prod.ext (congrArg (fun r : AddCircle (1 : ℝ) × ℝ => r.1) hpq)
      (Subtype.ext (congrArg (fun r : AddCircle (1 : ℝ) × ℝ => r.2) hpq))
  · exact ((cuspInclusion_isOpenMap Γ γ).comp
      (parabolicQuotientHomeomorph P γ 1 hForm).symm.isOpenMap).comp
      (IsOpenMap.id.prodMap isOpen_Ioi.isOpenMap_subtype_val)

private theorem log_half_negative : Real.log (1 / 2 : ℝ) < 0 :=
  Real.log_neg (by norm_num) (by norm_num)

/-- Actual length-one open cusp cylinder, with the original ambient topology. -/
theorem actual_unit_cusp_isOpenEmbedding (hγ : γ ∈ primitiveParabolics Γ) :
    IsOpenEmbedding (actualOpenCuspCylinder Γ γ P 1 hForm unitCuspCut) := by
  apply wide_cylinder_open_embedding Γ γ P hForm hγ
  rw [unit_cusp_cutHeight]
  exact log_half_negative.le

/-- The complete closed length-one tail, including its horocycle at depth
zero, is embedded in the original surface. -/
theorem actual_unit_cusp_isClosedEmbedding (hγ : γ ∈ primitiveParabolics Γ) :
    IsClosedEmbedding (actualClosedTail Γ γ P 1 hForm unitCuspCut) := by
  let i : Ici (cuspCutHeight 1 unitCuspCut) → Ioi (Real.log (1 / 2)) :=
    fun x => ⟨x.val, log_half_negative.trans_le (by
      have hx : cuspCutHeight 1 unitCuspCut ≤ x.val := x.property
      simpa only [unit_cusp_cutHeight] using hx)⟩
  have hi : IsEmbedding i :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
      continuous_subtype_val IsEmbedding.subtypeVal
  refine ⟨(wide_cylinder_open_embedding Γ γ P hForm hγ _ le_rfl).isEmbedding.comp
    (IsEmbedding.id.prodMap hi), ?_⟩
  rw [range_actualClosedTail Γ γ P 1 hForm (by norm_num) unitCuspCut unitCuspCut_pos]
  exact isClosed_closure

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem closed_tail_subset_wide_period :
    range (actualClosedTail Γ γ P 1 hForm unitCuspCut) ⊆
      OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 (1 / 2)) := by
  rintro _ ⟨p, rfl⟩
  have hp : Real.log (1 / 2) < p.2.val := log_half_negative.trans_le (by
    have h : cuspCutHeight 1 unitCuspCut ≤ p.2.val := p.2.property
    simpa only [unit_cusp_cutHeight] using h)
  obtain ⟨z, hz, he⟩ := exists_wide_strip_lift (p.1, p.2.val) hp
  refine ⟨P • z, ⟨z, hz, rfl⟩, ?_⟩
  rw [← cylinder_apply_framed Γ γ P hForm z, he]
  rfl

/-- Distinct primitive cusp classes have disjoint entire closed unit
neighborhoods, because their wider open neighborhoods are disjoint. -/
theorem actual_closed_unit_cusps_disjoint (hγ : γ ∈ primitiveParabolics Γ)
    (δ : Γ) (Q : SL(2, ℝ)) (hδ : δ ∈ primitiveParabolics Γ)
    (hQ : inFrame Q δ = unipotent 1 ∨ inFrame Q δ = -unipotent 1)
    (hDistinct : ¬ ∃ b : Γ, δ = b * γ * b⁻¹ ∨ δ = b * γ⁻¹ * b⁻¹) :
    Disjoint (range (actualClosedTail Γ γ P 1 hForm unitCuspCut))
      (range (actualClosedTail Γ δ Q 1 hQ unitCuspCut)) :=
  (actual_distinct_wide_cusp_disjoint Γ P Q γ δ hγ hδ hForm hQ hDistinct (1 / 2) le_rfl).mono
    (closed_tail_subset_wide_period Γ γ P hForm) (closed_tail_subset_wide_period Γ δ Q hQ)

/-- Appendix Sᵃ's unit collars and original projected area, on the same
actual quotient and the same chosen primitive cusp frames. No finite-area
or finite-topological-type hypothesis is needed. -/
theorem actual_complete_unit_cusp_collars (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] :
    ∃ (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
      (P : ParabolicCuspClass Γ → SL(2, ℝ)),
      (∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c) ∧
      ∃ (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨
        inFrame (P c) (g c).val = -unipotent 1)
        (T : OrbitSurface Γ → OrbitSurface Γ),
        (∀ c, IsOpenEmbedding (actualOpenCuspCylinder Γ (g c).val (P c) 1 (hFrame c) unitCuspCut) ∧
          range (actualOpenCuspCylinder Γ (g c).val (P c) 1 (hFrame c) unitCuspCut) =
            cuspClassRegionAt Γ unitCuspCut c) ∧
        (∀ c, IsClosedEmbedding (actualClosedTail Γ (g c).val (P c) 1 (hFrame c) unitCuspCut) ∧
          range (actualClosedTail Γ (g c).val (P c) 1 (hFrame c) unitCuspCut) =
            closure (cuspClassRegionAt Γ unitCuspCut c)) ∧
        Pairwise (Disjoint on fun c => closure (cuspClassRegionAt Γ unitCuspCut c)) ∧
        let K := (⋃ c, cuspClassRegionAt Γ unitCuspCut c)ᶜ
        Measurable T ∧ range T = K ∧ IsClosed K ∧
        (∀ x ∈ K, T x = x) ∧
        (∀ c z, z ∈ horoballStrip 1 1 →
          T (OrbitSurface.projection Γ (P c • z)) = physicalHorocyclePoint Γ (P c) 1 (by norm_num) z.re) ∧
        Measure.map T (OrbitSurface.area Γ) = (OrbitSurface.area Γ).restrict K +
          Measure.sum (fun c => physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)) := by
  obtain ⟨g, P, hClass, hFrame, T, hT, hVertical, hId, hRange, hClosed, hArea⟩ :=
    actual_complete_unit_cusp_projection_area Γ
  have hCusp (c : ParabolicCuspClass Γ) :
      cuspRegion Γ unitCuspCut (g c).val = cuspClassRegionAt Γ unitCuspCut c := by
    exact (cuspClassRegionAt_mk Γ unitCuspCut (g c)).symm.trans
      (congrArg (cuspClassRegionAt Γ unitCuspCut) (hClass c))
  have hOpen (c : ParabolicCuspClass Γ) :
      range (actualOpenCuspCylinder Γ (g c).val (P c) 1 (hFrame c) unitCuspCut) =
        cuspClassRegionAt Γ unitCuspCut c :=
    (range_actualOpenCuspCylinder Γ _ _ _ _ one_ne_zero _ unitCuspCut_pos).trans (hCusp c)
  have hTail (c : ParabolicCuspClass Γ) :
      range (actualClosedTail Γ (g c).val (P c) 1 (hFrame c) unitCuspCut) =
        closure (cuspClassRegionAt Γ unitCuspCut c) :=
    (range_actualClosedTail Γ _ _ _ _ one_ne_zero _ unitCuspCut_pos).trans (congrArg closure (hCusp c))
  have hDis : Pairwise (Disjoint on fun c => closure (cuspClassRegionAt Γ unitCuspCut c)) := by
    intro c d hcd
    have hDistinct : ¬ ∃ b : Γ, (g d).val = b * (g c).val * b⁻¹ ∨
        (g d).val = b * (g c).val⁻¹ * b⁻¹ := by
      intro h
      exact hcd ((hClass c).symm.trans (((parabolicCuspClass_eq_iff Γ (g c) (g d)).mpr h).trans (hClass d)))
    change Disjoint (closure (cuspClassRegionAt Γ unitCuspCut c))
      (closure (cuspClassRegionAt Γ unitCuspCut d))
    rw [← hTail c, ← hTail d]
    exact actual_closed_unit_cusps_disjoint Γ _ _ _ (g c).property _ _ (g d).property _ hDistinct
  have hC (c : ParabolicCuspClass Γ) :
      OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1) =
        cuspClassRegionAt Γ unitCuspCut c := by
    rw [actual_unit_cusp_region_eq_cut Γ (P c) (g c) (hFrame c), hClass c]
  simp_rw [hC] at hId hRange hClosed hArea
  refine ⟨g, P, hClass, hFrame, T, ?_, ?_, hDis, hT, hRange, hClosed, ?_, hVertical, hArea⟩
  · exact fun c => ⟨actual_unit_cusp_isOpenEmbedding Γ _ _ _ (g c).property, hOpen c⟩
  · exact fun c => ⟨actual_unit_cusp_isClosedEmbedding Γ _ _ _ (g c).property, hTail c⟩
  · exact fun x hx => hId x (fun c hc => hx (mem_iUnion.mpr ⟨c, hc⟩))

end WP.Geometry.HyperbolicCusps
