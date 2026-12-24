import Papers.WP.Proof.Geometry.ActualPrimitivePoleReduction

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicDirichlet

/-- Smaller genuine depths have larger genuine (nonlogarithmic) horocycle heights. -/
theorem actualHorocycleHeight_le_of_depth_le (q : ℝ) {δ E : ℝ}
    (hδ : 0 < δ) (hδE : δ ≤ E) : actualHorocycleHeight q E ≤ actualHorocycleHeight q δ := by
  exact div_le_div_of_nonneg_left (abs_nonneg q)
    (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hδ))
    (mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr hδE) (by norm_num))

theorem actualClosedCuspCap_antitone (P : SL(2, ℝ)) {H K : ℝ} (hHK : H ≤ K) :
    actualClosedCuspCap P K ⊆ actualClosedCuspCap P H :=
  closure_mono (image_mono fun _ hz => hHK.trans hz)

/-- The genuine original displacement cap has exactly its actual frame-height test,
for either trace sign and either signed real period. -/
theorem mem_displacementRegion_iff_actual_height (P A : SL(2, ℝ)) (q δ : ℝ)
    (hδ : 0 < δ) (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (z : ℍ) : z ∈ displacementRegion A δ ↔ actualHorocycleHeight q δ < (P⁻¹ • z).im := by
  rw [displacementRegion_horoball P A q δ hδ hform]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [inv_smul_smul, horoball, mem_ofPred_eq, actualHorocycleHeight] using hw
  · intro hz
    exact ⟨P⁻¹ • z, hz, smul_inv_smul P z⟩

/-- Uniformly deeper than one constructed positive depth, every original meeting
primitive whose true pole is OUTSIDE the same full PF has no cap point in D. -/
theorem exists_depth_excluding_extra_primitive_poles (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      ∀ (β : Γ) (hβF : β ∈ finiteMeetingPrimitiveLifts Γ hf o ho),
        let hβ := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho β).mp hβF).1
        actualPrimitivePole Γ β hβ ∉ fullKleinPolyhedron Γ o F →
          Disjoint (dirichletCell Γ o) (displacementRegion (β : SL(2, ℝ)) δ) := by
  classical
  let prim (β : finiteMeetingPrimitiveLifts Γ hf o ho) :=
    ((mem_finiteMeetingPrimitiveLifts Γ hf o ho β).mp β.property).1
  let J := {β : finiteMeetingPrimitiveLifts Γ hf o ho //
    actualPrimitivePole Γ β (prim β) ∉ fullKleinPolyhedron Γ o F}
  let P (j : J) := actualPrimitiveFrame Γ j.val (prim j.val)
  let q (j : J) := actualPrimitivePeriod Γ j.val (prim j.val)
  choose Y hY hcap using fun j : J =>
    exists_height_cap_disjoint_full Γ o F (P j) j.property
  obtain ⟨ε, hε, hεe, hh⟩ := exists_uniform_horocycle_depth q Y
    (fun j => (actualPrimitiveFrame_spec Γ j.val (prim j.val)).1) hY
  refine ⟨ε, hε, hεe, fun δ hδ hδε β hβF hpole => disjoint_left.mpr fun z hzD hzcap => ?_⟩
  let j : J := ⟨⟨β, hβF⟩, hpole⟩
  have hfheight := (mem_displacementRegion_iff_actual_height (P j) β (q j) δ hδ
    (actualPrimitiveFrame_spec Γ β (prim j.val)).2 z).mp hzcap
  have hKcap : klein z ∈ actualClosedCuspCap (P j) (actualHorocycleHeight (q j) δ) :=
    subset_closure ⟨z, hfheight.le, rfl⟩
  have hKfull : klein z ∈ fullKleinPolyhedron Γ o F := by
    intro γ hγ
    exact (dist_le_iff_klein_halfplane o (γ • o) z).mp ((hD ▸ hzD) γ hγ)
  exact disjoint_left.mp (hcap j _ ((hh j).trans_le
    (actualHorocycleHeight_le_of_depth_le (q j) hδ hδε))) hKcap hKfull

/-- The SAME actual depth core lift is obtained by removing only its original ideal
corner caps. Extra nonideal-pole lifts are excluded by proof, not by an interface input.
The constructed depth can be smaller than any specified positive σ. -/
theorem exists_exact_ideal_truncation_depth (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (γ : ActualIdealIndex Γ o F hD → Γ) (P : ActualIdealIndex Γ o F hD → SL(2, ℝ))
    (q : ActualIdealIndex Γ o F hD → ℝ)
    (hprim : ∀ i, γ i ∈ primitiveParabolics Γ) (hq : ∀ i, q i ≠ 0)
    (hform : ∀ i, inFrame (P i) (γ i) = unipotent (q i) ∨
      inFrame (P i) (γ i) = -unipotent (q i))
    (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < σ ∧ δ < 1 / 8 ∧
      actualTruncatedCell Γ o δ = dirichletCell Γ o \
        ⋃ i : ActualIdealIndex Γ o F hD,
          {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im} ∧
      (∀ i : ActualIdealIndex Γ o F hD, actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) <
        actualHorocycleHeight (q i) δ) ∧
      (∀ i, Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
        (actualIdealForbidden Γ o F hD i)) ∧
      Pairwise (fun i j => Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
        (actualClosedCuspCap (P j) (actualHorocycleHeight (q j) δ))) := by
  classical
  obtain ⟨ε, hε, hεe, hextra⟩ := exists_depth_excluding_extra_primitive_poles Γ hf o ho F hD
  obtain ⟨E, hE, hEe, hhighE, _, havoidE, hdisjE⟩ :=
    exists_actual_uniform_ideal_cuts Γ hf o F hD P q hq hpole
  let δ := min σ (min ε E) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδσ : δ < σ := by dsimp [δ]; linarith [min_le_left σ (min ε E)]
  have hδε : δ < ε := by
    dsimp [δ]
    linarith [min_le_right σ (min ε E), min_le_left ε E]
  have hδE : δ < E := by
    dsimp [δ]
    linarith [min_le_right σ (min ε E), min_le_right ε E]
  have hδe : δ < 1 / 8 := hδE.trans hEe
  have hsub (i) : actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ) ⊆
      actualClosedCuspCap (P i) (actualHorocycleHeight (q i) E) :=
    actualClosedCuspCap_antitone (P i) (actualHorocycleHeight_le_of_depth_le (q i) hδ hδE.le)
  refine ⟨δ, hδ, hδσ, hδe, ?_, (fun i => (hhighE i).trans_le
    (actualHorocycleHeight_le_of_depth_le (q i) hδ hδE.le)),
    (fun i => (havoidE i).mono_left (hsub i)), fun i j hij =>
      (hdisjE hij).mono (hsub i) (hsub j)⟩
  ext z
  constructor
  · rintro ⟨hzD, hzcore⟩
    refine ⟨hzD, fun hthin => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hthin
    have hzsmall := (mem_displacementRegion_iff_actual_height (P i) (γ i) (q i) δ hδ
      (hform i) z).mpr hi
    exact hzcore ⟨z, rfl, γ i, (hprim i).1, (hprim i).2.1, hzsmall⟩
  · rintro ⟨hzD, hnot⟩
    refine ⟨hzD, fun hthin => ?_⟩
    obtain ⟨β, hβ, hzβ⟩ := exists_primitive_small_mover_at_lift Γ δ z hthin
    have hβF : β ∈ finiteMeetingPrimitiveLifts Γ hf o ho := by
      apply (mem_finiteMeetingPrimitiveLifts Γ hf o ho β).mpr
      refine ⟨hβ, z, ?_, hzD⟩
      change dist z ((β : SL(2, ℝ)) • z) ≤ 1 / 4
      change dist z ((β : SL(2, ℝ)) • z) < 2 * δ at hzβ
      linarith
    by_cases hp : actualPrimitivePole Γ β hβ ∈ fullKleinPolyhedron Γ o F
    · obtain ⟨i, hi | hi⟩ := primitive_with_pole_in_full_eq_corner_or_inv Γ hf o F hD
        γ P q hprim hq hform hpole β hβ hp
      · apply hnot
        exact mem_iUnion.mpr ⟨i, (mem_displacementRegion_iff_actual_height
          (P i) (γ i) (q i) δ hδ (hform i) z).mp (hi ▸ hzβ)⟩
      · have hzγ : z ∈ displacementRegion (γ i : SL(2, ℝ)) δ := by
          simpa only [hi, Subgroup.coe_inv, displacementRegion_inv] using hzβ
        exact hnot (mem_iUnion.mpr ⟨i, (mem_displacementRegion_iff_actual_height
          (P i) (γ i) (q i) δ hδ (hform i) z).mp hzγ⟩)
    · exact disjoint_left.mp (hextra δ hδ hδε.le β hβF hp) hzD hzβ

end WP.Geometry.HyperbolicDirichlet
