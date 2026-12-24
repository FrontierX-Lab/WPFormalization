import Papers.WP.Proof.Local.DisjointCarriers.ActualMovingInwardCuffFrame
import Papers.WP.Proof.Geometry.MarkedParabolicPants.ContinuousMarkedAxialPoint
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.PeripheralBorel

/-! An open actual parameter patch carries joint continuous inward cuff
frames with one fixed sign for the physical signed deck periods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.Stage1.MarkedPantsFamilyProposal
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicCollar

/-- Physical cuff frames vary continuously on an original open parameter
neighborhood, with a single orientation across that entire neighborhood. -/
theorem actual_moving_marked_peripheral_inward_frame_on_open {R : CofiniteSurfaceGroup}
    {n : ℕ} {B : PeripheralSystem R.val n} {X : Type*} [TopologicalSpace X]
    (L : X → Fin n → ℝ) (ρ : ∀ x, MarkedRepresentation B (L x))
    (hρ : Continuous (fun x => (ρ x).val)) (i : Fin n) (hL : ∀ x, 0 < L x i) (x₀ : X) :
    ∃ (U : Set X) (P : X → SL(2, ℝ)) (ε : ℤ), IsOpen U ∧ x₀ ∈ U ∧ ContinuousOn P U ∧
      (ε = 1 ∨ ε = -1) ∧ ∀ x ∈ U,
        axisSet ((ρ x).val.hom (B.generator i)) = range (conjugateAxis (P x)) ∧
        (∀ z ∈ coreDomain (ρ x).val.hom.range, 0 ≤ ((P x)⁻¹ • z).re) ∧
        ((ρ x).val.hom (B.generator i)) ^ ε = physicalAxisTranslation (P x) (L x i) := by
  let g (x : X) := (ρ x).val.hom (B.generator i)
  have hG : Continuous g := (continuous_representation_evaluation R (B.generator i)).comp hρ
  let F (x : X) : {a : PSL2 // IsAxial a} := ⟨g x, (ρ x).property.boundary_axial i (hL x)⟩
  let A := positiveAxialSLLift ∘ F
  have hA : Continuous A := continuous_positiveAxialSLLift.comp (hG.subtype_mk _)
  have hTrace : 2 < Matrix.trace (A x₀).val := positiveAxialSLLift_trace (F x₀)
  obtain ⟨U, Q, hU, hU₀, hQ, hFrame⟩ := positive_axial_frame_continuousOn_open hA hTrace
  let π : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  have hRead (x : X) (hx : x ∈ U) :
      g x = physicalAxisTranslation (Q x) (L x i) ∧
      axisSet (g x) = range (conjugateAxis (Q x)) := by
    obtain ⟨hP, hPhysical⟩ := hFrame x hx
    let t := traceLength (A x)
    have hEq : g x = physicalAxisTranslation (Q x) t := by
      change g x = π (Q x * diagonal t * (Q x)⁻¹)
      have hAx : π (A x) = g x := positiveAxialSLLift_project (F x)
      rw [← hAx]
      exact congrArg π hPhysical
    have hPeriod (u : ℝ) : g x • conjugateAxis (Q x) u = conjugateAxis (Q x) (u + t) := by
      rw [hEq]
      change (Q x * diagonal t * (Q x)⁻¹) • (Q x • axis u) = Q x • axis (u + t)
      simp only [mul_smul, inv_smul_smul, diagonal_axis]
    have ht : t = L x i := (psl_period_eq_translationLength (g x) (conjugateAxis (Q x))
      (isometry_conjugateAxis _) t hP hPeriod).trans ((ρ x).property.boundary_length i (hL x))
    exact ⟨ht ▸ hEq,
      hEq ▸ actual_normalized_fricke_axis_eq_range (Q x) hP⟩
  obtain ⟨o, ho⟩ := (ρ x₀).property.core_interior_nonempty
  have hN : ((Q x₀)⁻¹ • o).re ≠ 0 := by
    intro hz
    have hWall := (ρ x₀).property.boundary_frontier i (hL x₀)
    have hz' : o ∈ axisSet (g x₀) := by
      rw [(hRead x₀ hU₀).2]
      exact (frame_axis_iff (Q x₀) o).mpr hz
    exact disjoint_interior_frontier.le_bot ⟨ho, hWall hz'⟩
  have hOrient : ∃ (P : X → SL(2, ℝ)) (ε : ℤ), ContinuousOn P U ∧
      0 < ((P x₀)⁻¹ • o).re ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ x ∈ U, axisSet (g x) = range (conjugateAxis (P x)) ∧
        g x ^ ε = physicalAxisTranslation (P x) (L x i) := by
    rcases lt_or_gt_of_ne hN with hNeg | hPos
    · let P (x : X) := Q x * quarterTurn
      refine ⟨P, -1, hQ.mul continuousOn_const, ?_, Or.inr rfl, fun x hx => ?_⟩
      · change 0 < (((Q x₀ * quarterTurn)⁻¹) • o).re
        rw [mul_inv_rev, mul_smul]
        exact quarterTurn_inv_positive ((Q x₀)⁻¹ • o) hNeg
      · refine ⟨(hRead x hx).2.trans (range_conjugateAxis_quarterTurn (Q x)).symm, ?_⟩
        rw [zpow_neg_one, (hRead x hx).1]
        change (π (Q x * diagonal (L x i) * (Q x)⁻¹))⁻¹ =
          π ((Q x * quarterTurn) * diagonal (L x i) * (Q x * quarterTurn)⁻¹)
        rw [quarterTurn_frameTranslation, map_inv]
    · exact ⟨Q, 1, hQ, hPos, Or.inl rfl, fun x hx => ⟨(hRead x hx).2,
        (zpow_one (g x)).trans (hRead x hx).1⟩⟩
  obtain ⟨P, ε, hP, hP₀, hε, hReadP⟩ := hOrient
  have hPa : ContinuousAt P x₀ := hP.continuousAt (hU.mem_nhds hU₀)
  have ht : Tendsto (fun x : X => (x, o)) (𝓝 x₀) (𝓝 (x₀, o)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hNear : ∀ᶠ x in 𝓝 x₀, o ∈ interior (coreDomain (ρ x).val.hom.range) :=
    ht.eventually (actual_fricke_core_interior_moving (fun x => (ρ x).val) hρ.continuousAt ho)
  have hPos : ∀ᶠ x in 𝓝 x₀, 0 < ((P x)⁻¹ • o).re :=
    (UpperHalfPlane.continuous_re.continuousAt.comp' (hPa.inv.smul continuousAt_const)).eventually
      (lt_mem_nhds hP₀)
  obtain ⟨V, hKeep, hV, hV₀⟩ := mem_nhds_iff.mp (hNear.and hPos)
  refine ⟨U ∩ V, P, ε, hU.inter hV, ⟨hU₀, hV₀⟩, hP.mono inter_subset_left, hε, ?_⟩
  intro x hx
  have hK := hKeep hx.2
  obtain ⟨hAxis, hTrans⟩ := hReadP x hx.1
  have hWall : range (conjugateAxis (P x)) ⊆ frontier (coreDomain (ρ x).val.hom.range) :=
    hAxis ▸ (ρ x).property.boundary_frontier i (hL x)
  exact ⟨hAxis, actual_inward_halfplane_from_core_point _ _ o hK.1 hWall hK.2, hTrans⟩

end WP.V5.Stage1.DisjointCarriers
