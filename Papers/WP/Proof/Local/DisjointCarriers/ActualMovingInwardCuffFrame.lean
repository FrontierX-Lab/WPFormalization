import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.FrickeMovingCoreInterior
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.MarkedFrickeNormalForms
import Papers.WP.Proof.Local.FullWordCut.AxisSets
import Papers.WP.Proof.Geometry.BoundaryOutsidePingPong

/-! A prescribed inward frame of a physical peripheral cuff continues on
the moving actual convex cores, with the same orientation of its deck word. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.Local.FullWordCut WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicCollar

/-- A single actual interior witness orients the entire convex-core halfplane. -/
theorem actual_inward_halfplane_from_core_point
    (H : Subgroup PSL2) (Q : SL(2, ℝ)) (o : ℍ) (ho : o ∈ interior (coreDomain H))
    (hQ : range (conjugateAxis Q) ⊆ frontier (coreDomain H))
    (hPos : 0 < (Q⁻¹ • o).re) :
    ∀ z ∈ coreDomain H, 0 ≤ (Q⁻¹ • z).re := by
  let W : BoundaryWall (coreDomain H) := ⟨range (conjugateAxis Q), Q, rfl, hQ⟩
  let F := wallFrame (coreDomain H) o ho W
  have hF := wallFrame_spec (coreDomain H) o ho W
  intro z hz
  apply le_of_not_gt
  intro hn
  exact (not_lt_of_ge (wall_inside_nonneg (coreDomain H) (coreDomain_convex H) o ho W z hz))
    ((same_axis_positive_negative_iff Q F hF.1.symm o hPos hF.2 z).mp hn)

/-- Continue the original axial frame through its prescribed inward
normalization at the base point. Both axial period and chosen sign are
retained and the whole moving actual core lies in its inward halfplane. -/
theorem actual_moving_inward_cuff_frame_through {R : CofiniteSurfaceGroup}
    {X : Type*} [TopologicalSpace X] (ρ : X → Representation R) {x₀ : X}
    (hρ : ContinuousAt ρ x₀) (w : Deck R.val) (L : X → ℝ) (hL₀ : 0 < L x₀)
    (hL : ∀ᶠ x in 𝓝 x₀, physicalLength ((ρ x).hom w) = L x)
    (hWall : ∀ᶠ x in 𝓝 x₀, axisSet ((ρ x).hom w) ⊆ frontier (coreDomain (ρ x).hom.range))
    (o : ℍ) (ho : o ∈ interior (coreDomain (ρ x₀).hom.range))
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (P₀ : SL(2, ℝ))
    (hP₀ : ((ρ x₀).hom w) ^ ε = physicalAxisTranslation P₀ (L x₀))
    (hIn : ∀ z ∈ coreDomain (ρ x₀).hom.range, 0 ≤ (P₀⁻¹ • z).re) :
    ∃ P : X → SL(2, ℝ), ContinuousAt P x₀ ∧ P x₀ = P₀ ∧
      ∀ᶠ x in 𝓝 x₀, 0 < L x ∧
        axisSet ((ρ x).hom w) = range (conjugateAxis (P x)) ∧
        (∀ z ∈ coreDomain (ρ x).hom.range, 0 ≤ ((P x)⁻¹ • z).re) ∧
        ((ρ x).hom w) ^ ε = physicalAxisTranslation (P x) (L x) := by
  let g (x : X) := (ρ x).hom w
  let A (x : X) := g x ^ ε
  let π : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  change A x₀ = physicalAxisTranslation P₀ (L x₀) at hP₀
  have hG : ContinuousAt g x₀ := (continuous_representation_evaluation R w).continuousAt.comp' hρ
  have hA : ContinuousAt A x₀ := by
    rcases hε with hε | hε
    · simpa only [A, hε, zpow_one] using hG
    · have hInv : ContinuousAt (fun x => (g x)⁻¹) x₀ := hG.inv
      simpa only [A, hε, zpow_neg_one] using hInv
  have hAx (x : X) : axisSet (A x) = axisSet (g x) := by
    rcases hε with hε | hε
    · simp only [A, hε, zpow_one]
    · simp only [A, hε, zpow_neg_one, axisSet_inv]
  have hLen (x : X) : physicalLength (A x) = physicalLength (g x) := by
    rcases hε with hε | hε
    · simp only [A, hε, zpow_one]
    · simp only [A, hε, zpow_neg_one, physicalLength_inv]
  have hAt : A x₀ = π P₀ * π (diagonal (L x₀)) * (π P₀)⁻¹ := by
    change A x₀ = π (P₀ * diagonal (L x₀) * P₀⁻¹) at hP₀
    simpa only [map_mul, map_inv] using hP₀
  have hAx₀ : axisSet (g x₀) = range (conjugateAxis P₀) := by
    rw [← hAx, hP₀]
    exact actual_normalized_fricke_axis_eq_range P₀ hL₀
  have hPo : 0 < (P₀⁻¹ • o).re := by
    apply lt_of_le_of_ne (hIn o (interior_subset ho))
    intro hZero
    have hFront : o ∈ frontier (coreDomain (ρ x₀).hom.range) :=
      hWall.self_of_nhds (hAx₀ ▸ (frame_axis_iff P₀ o).mpr hZero.symm)
    exact disjoint_interior_frontier.le_bot ⟨ho, hFront⟩
  obtain ⟨P, hP, hPAt, hFrame⟩ := actual_axial_frame_continuous_locally_through hA P₀ (L x₀) hL₀ hAt
  have ht : Tendsto (fun x : X => (x, o)) (𝓝 x₀) (𝓝 (x₀, o)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hNear : ∀ᶠ x in 𝓝 x₀, o ∈ interior (coreDomain (ρ x).hom.range) :=
    ht.eventually (actual_fricke_core_interior_moving ρ hρ ho)
  have hPos : ∀ᶠ x in 𝓝 x₀, 0 < ((P x)⁻¹ • o).re :=
    (UpperHalfPlane.continuous_re.continuousAt.comp' (hP.inv.smul continuousAt_const)).eventually
      (lt_mem_nhds (show 0 < ((P x₀)⁻¹ • o).re from hPAt.symm ▸ hPo))
  refine ⟨P, hP, hPAt, ?_⟩
  filter_upwards [hWall, hL, hNear, hPos, hFrame] with x hWx hLx hoX hPosX hx
  obtain ⟨t, ht, hT⟩ := hx
  have hTranslation : A x = physicalAxisTranslation (P x) t := by
    change A x = π (P x * diagonal t * (P x)⁻¹)
    rw [map_mul, map_mul, map_inv]
    exact hT
  have hPeriod (u : ℝ) : A x • conjugateAxis (P x) u = conjugateAxis (P x) (u + t) := by
    rw [hTranslation]
    change (P x * diagonal t * (P x)⁻¹) • (P x • axis u) = P x • axis (u + t)
    simp only [mul_smul, inv_smul_smul, diagonal_axis]
  have hEq : t = L x :=
    (psl_period_eq_translationLength (A x) (conjugateAxis (P x)) (isometry_conjugateAxis _)
      t ht hPeriod).trans ((hLen x).trans hLx)
  have hAxis : axisSet (g x) = range (conjugateAxis (P x)) := by
    rw [← hAx, hTranslation]
    exact actual_normalized_fricke_axis_eq_range (P x) ht
  refine ⟨hEq ▸ ht, hAxis, actual_inward_halfplane_from_core_point _ _ o hoX ?_ hPosX, ?_⟩
  · exact hAxis ▸ hWx
  · exact hEq ▸ hTranslation

/-- The continuation belongs to the actual named positive peripheral of the
marked family, so its length and frontier hypotheses come from that family. -/
theorem actual_moving_marked_peripheral_inward_frame_through {R : CofiniteSurfaceGroup}
    {n : ℕ} {B : PeripheralSystem R.val n} {X : Type*} [TopologicalSpace X]
    (L : X → Fin n → ℝ) (ρ : ∀ x, MarkedRepresentation B (L x)) {x₀ : X}
    (hρ : ContinuousAt (fun x => (ρ x).val) x₀) (i : Fin n)
    (hL : ContinuousAt (fun x => L x i) x₀) (hL₀ : 0 < L x₀ i)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (P₀ : SL(2, ℝ))
    (hP₀ : ((ρ x₀).val.hom (B.generator i)) ^ ε = physicalAxisTranslation P₀ (L x₀ i))
    (hIn : ∀ z ∈ coreDomain (ρ x₀).val.hom.range, 0 ≤ (P₀⁻¹ • z).re) :
    ∃ P : X → SL(2, ℝ), ContinuousAt P x₀ ∧ P x₀ = P₀ ∧
      ∀ᶠ x in 𝓝 x₀, 0 < L x i ∧
        axisSet ((ρ x).val.hom (B.generator i)) = range (conjugateAxis (P x)) ∧
        (∀ z ∈ coreDomain (ρ x).val.hom.range, 0 ≤ ((P x)⁻¹ • z).re) ∧
        ((ρ x).val.hom (B.generator i)) ^ ε = physicalAxisTranslation (P x) (L x i) := by
  obtain ⟨z, hz⟩ := (ρ x₀).property.core_interior_nonempty
  have hPos : ∀ᶠ x in 𝓝 x₀, 0 < L x i := hL.eventually (lt_mem_nhds hL₀)
  exact actual_moving_inward_cuff_frame_through (fun x => (ρ x).val) hρ (B.generator i) _ hL₀
    (hPos.mono fun x hx => (ρ x).property.boundary_length i hx)
    (hPos.mono fun x hx => (ρ x).property.boundary_frontier i hx) z hz ε hε P₀ hP₀ hIn

end WP.V5.Stage1.DisjointCarriers
