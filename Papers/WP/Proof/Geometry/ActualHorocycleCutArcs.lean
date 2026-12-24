import Papers.WP.Proof.Geometry.ActualIdealCutEndpoints

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The actual horocycle arc runs from the previous side (right coordinate) to the next
side (left coordinate), consistently with the original positive polygon boundary. -/
def framedHorocycleArc (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y) (l r : ℝ) : I → ℍ :=
  fun t => framedHorocyclePoint P Y hY ((1 - (t : ℝ)) * r + (t : ℝ) * l)

theorem continuous_framedHorocycleArc (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y) (l r : ℝ) :
    Continuous (framedHorocycleArc P Y hY l r) := by
  apply (continuous_const_smul P).comp
  apply Continuous.upperHalfPlaneMk
  have hf : Continuous (fun t : I => (1 - (t : ℝ)) * r + (t : ℝ) * l) :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hc := (Complex.continuous_ofReal.comp hf).add
    (continuous_const : Continuous (fun _ : I => (Y : ℂ) * Complex.I))
  convert hc using 1
  funext t
  apply Complex.ext <;> simp

@[simp] theorem framedHorocycleArc_zero (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y) (l r : ℝ) :
    framedHorocycleArc P Y hY l r 0 = framedHorocyclePoint P Y hY r := by
  simp [framedHorocycleArc]

@[simp] theorem framedHorocycleArc_one (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y) (l r : ℝ) :
    framedHorocycleArc P Y hY l r 1 = framedHorocyclePoint P Y hY l := by
  simp [framedHorocycleArc]

@[simp] theorem framedHorocycleArc_im (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (l r : ℝ) (t : I) : (P⁻¹ • framedHorocycleArc P Y hY l r t).im = Y := by
  simp [framedHorocycleArc]

theorem framedHorocycleArc_injective (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (l r : ℝ) (hlr : l < r) : Function.Injective (framedHorocycleArc P Y hY l r) := by
  intro s t he
  have hh := framedHorocyclePoint_injective P Y hY he
  apply Subtype.ext
  nlinarith

theorem framedHorocyclePoint_eq_of_im (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (z : ℍ) (hz : (P⁻¹ • z).im = Y) :
    framedHorocyclePoint P Y hY (P⁻¹ • z).re = z := by
  have he : (⟨⟨(P⁻¹ • z).re, Y⟩, hY⟩ : ℍ) = P⁻¹ • z := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · rfl
    · exact hz.symm
  unfold framedHorocyclePoint
  rw [he, smul_inv_smul]

/-- Every point of the actual arc lies in its actual closed cap. -/
theorem framedHorocycleArc_klein_subset_cap (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (l r : ℝ) : klein '' range (framedHorocycleArc P Y hY l r) ⊆ actualClosedCuspCap P Y := by
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  exact subset_closure ⟨framedHorocycleArc P Y hY l r t, by simp, rfl⟩

/-- Exact range in the original upper half plane, not a model copy of the horocycle. -/
theorem range_framedHorocycleArc (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (l r : ℝ) (hlr : l < r) :
    range (framedHorocycleArc P Y hY l r) =
      {z : ℍ | (P⁻¹ • z).im = Y ∧ l ≤ (P⁻¹ • z).re ∧ (P⁻¹ • z).re ≤ r} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨by simp, ?_, ?_⟩ <;>
      simp only [framedHorocycleArc, framedHorocyclePoint_re] <;>
      nlinarith [t.property.1, t.property.2]
  · rintro ⟨hz, hzl, hzr⟩
    let t : I := ⟨(r - (P⁻¹ • z).re) / (r - l),
      (div_nonneg (by linarith) (by linarith)),
      (div_le_one (by linarith)).mpr (by linarith)⟩
    refine ⟨t, ?_⟩
    have he : (1 - (t : ℝ)) * r + (t : ℝ) * l = (P⁻¹ • z).re := by
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr hlr)]
      ring
    change framedHorocyclePoint P Y hY _ = z
    rw [he]
    exact framedHorocyclePoint_eq_of_im P Y hY z hz

end WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

/-- Above the constructed threshold the original cell meets this actual horocycle in
exactly this oriented arc. This is a local cut image, not a full core-frontier assertion. -/
theorem actual_horocycle_cut_arc_range (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hpole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
    (Y : ℝ) (hY : 0 < Y)
    (hhigh : actualIdealStripThreshold Γ hf o F hD i P hpole < Y) :
    range (framedHorocycleArc P Y hY (idealCornerLeft Γ o F hD i P)
      (idealCornerRight Γ o F hD i P)) = dirichletCell Γ o ∩ {z : ℍ | (P⁻¹ • z).im = Y} := by
  rw [range_framedHorocycleArc _ _ _ _ _
    (exists_ideal_corner_high_strip Γ hf o F hD i P hpole).1]
  ext z
  have hstrip := (actualIdealStripThreshold_spec Γ hf o F hD i P hpole).2
  constructor
  · rintro ⟨hz, hzl, hzr⟩
    exact ⟨(hstrip z (hz ▸ hhigh)).mpr ⟨hzl, hzr⟩, hz⟩
  · rintro ⟨hzD, hz⟩
    exact ⟨hz, (hstrip z (hz ▸ hhigh)).mp hzD⟩

/-- All nonendpoint points of the actual cut arc lie in the actual cell interior. -/
theorem actual_horocycle_cut_arc_interior (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hpole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
    (Y : ℝ) (hY : 0 < Y)
    (hhigh : actualIdealStripThreshold Γ hf o F hD i P hpole < Y)
    (t : I) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    framedHorocycleArc P Y hY (idealCornerLeft Γ o F hD i P)
      (idealCornerRight Γ o F hD i P) t ∈ interior (dirichletCell Γ o) := by
  let l := idealCornerLeft Γ o F hD i P
  let r := idealCornerRight Γ o F hD i P
  let B := actualIdealStripThreshold Γ hf o F hD i P hpole
  let U : Set ℍ := {z | B < (P⁻¹ • z).im ∧ l < (P⁻¹ • z).re ∧ (P⁻¹ • z).re < r}
  have hcR : Continuous (fun z : ℍ => (P⁻¹ • z).re) :=
    UpperHalfPlane.continuous_re.comp (continuous_const_smul P⁻¹)
  have hcI : Continuous (fun z : ℍ => (P⁻¹ • z).im) :=
    UpperHalfPlane.continuous_im.comp (continuous_const_smul P⁻¹)
  have ho : IsOpen U := (isOpen_lt continuous_const hcI).inter
    ((isOpen_lt continuous_const hcR).inter (isOpen_lt hcR continuous_const))
  have hs : U ⊆ dirichletCell Γ o := by
    rintro z ⟨hz, hzl, hzr⟩
    exact ((actualIdealStripThreshold_spec Γ hf o F hD i P hpole).2 z hz).mpr ⟨hzl.le, hzr.le⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (ho.mem_nhds ?_) hs
  change B < (P⁻¹ • framedHorocycleArc P Y hY l r t).im ∧ _
  simp only [framedHorocycleArc, framedHorocyclePoint_re, framedHorocyclePoint_im]
  have hlr : l < r := (exists_ideal_corner_high_strip Γ hf o F hD i P hpole).1
  exact ⟨hhigh, by nlinarith, by nlinarith⟩

/-- Same-object simultaneous output: actual primitive signed cusp frames, a single true
small depth, original OPEN-side cut endpoints and genuine oriented local cut arcs. -/
theorem exists_actual_oriented_horocycle_cuts (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    ∃ (γ : ActualIdealIndex Γ o F hD → Γ) (P : ActualIdealIndex Γ o F hD → SL(2, ℝ))
      (q : ActualIdealIndex Γ o F hD → ℝ) (δ : ℝ) (hδ : 0 < δ), δ < 1 / 8 ∧
      IsCompact (actualTruncatedCell Γ o δ) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (deepParabolicTruncation Γ δ)
        (deepParabolicTruncation Γ (1 / 8))) ∧
      ∃ hq : ∀ i, q i ≠ 0,
      (∀ i : ActualIdealIndex Γ o F hD,
        γ i ∈ finiteMeetingPrimitiveLifts Γ hf o ho ∧
        (inFrame (P i) (γ i) = unipotent (q i) ∨ inFrame (P i) (γ i) = -unipotent (q i)) ∧
        orderedDirichletVertex Γ o F hD i =
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I ∧
        let Y := actualHorocycleHeight (q i) δ
        let hY := actualHorocycleHeight_pos (q i) δ (hq i) hδ
        let l := idealCornerLeft Γ o F hD i (P i)
        let r := idealCornerRight Γ o F hD i (P i)
        let arc := framedHorocycleArc (P i) Y hY l r
        Continuous arc ∧ Function.Injective arc ∧
        range arc = dirichletCell Γ o ∩ {z : ℍ | ((P i)⁻¹ • z).im = Y} ∧
        klein (arc 0) ∈ openSegment ℝ
          (orderedDirichletVertex Γ o F hD ((finRotate (dirichletVertices Γ o F).card).symm i))
          (orderedDirichletVertex Γ o F hD i) ∧
        klein (arc 1) ∈ openSegment ℝ (orderedDirichletVertex Γ o F hD i)
          (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) ∧
        (∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → arc t ∈ interior (dirichletCell Γ o)) ∧
        (∀ t : I, dist (arc t) ((γ i : SL(2, ℝ)) • arc t) = 2 * δ) ∧
        Disjoint (actualClosedCuspCap (P i) Y) (actualIdealForbidden Γ o F hD i)) ∧
      Pairwise (fun i j => Disjoint
        (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
        (actualClosedCuspCap (P j) (actualHorocycleHeight (q j) δ))) := by
  classical
  obtain ⟨γ, P, q, hdata⟩ := exists_actual_ideal_frame_family Γ hf o ho F hD
  have hq (i) := (hdata i).2.1
  have hpole (i) := (hdata i).2.2.2
  obtain ⟨δ, hδ, hδe, hhigh, _, havoid, hdisj⟩ :=
    exists_actual_uniform_ideal_cuts Γ hf o F hD P q hq hpole
  refine ⟨γ, P, q, δ, hδ, hδe, isCompact_actualTruncatedCell Γ hf o δ hδ,
    ⟨actualCoreDepthEighthHomotopyEquiv Γ hf δ hδ (by linarith)⟩, hq, ?_, hdisj⟩
  intro i
  obtain ⟨_, _, hL, hR⟩ := actual_ideal_cut_endpoints Γ hf o F hD i (P i) (q i) δ
    (hq i) hδ (hpole i) (hhigh i) (havoid i)
  refine ⟨(hdata i).1, (hdata i).2.2.1, hpole i,
    continuous_framedHorocycleArc _ _ _ _ _, framedHorocycleArc_injective _ _ _ _ _
      (exists_ideal_corner_high_strip Γ hf o F hD i (P i) (hpole i)).1,
    actual_horocycle_cut_arc_range Γ hf o F hD i (P i) (hpole i) _ _ (hhigh i),
    ?_, ?_, ?_, ?_, havoid i⟩
  · simpa using hR
  · simpa using hL
  · exact actual_horocycle_cut_arc_interior Γ hf o F hD i (P i) (hpole i) _ _ (hhigh i)
  · intro t
    exact (actualHorocycleHeight_displacement (P i) (γ i) (q i) δ
      (hdata i).2.2.1 (hq i) hδ _).mpr (by simp)

end WP.Geometry.HyperbolicDirichlet
