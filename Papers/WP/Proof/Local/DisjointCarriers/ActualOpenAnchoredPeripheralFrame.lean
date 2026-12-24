import Papers.WP.Proof.Local.DisjointCarriers.ActualOpenMarkedPeripheralFrame

/-! Continue a normalized original inward cuff frame on an open patch
while keeping its given matrix and signed primitive at the base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.Stage1.MarkedPantsFamilyProposal
open WP.V5.Local.CoreMarking (physicalLength_inv)
open WP.V5.Local.CuspLabels (isAxial_inv)
open WP.V5.Local.FullWordCut (axisSet_inv)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicCollar

/-- The base matrix itself determines the moving inward frame, with the
same positive signed physical period throughout one open neighborhood. -/
theorem actual_moving_marked_peripheral_inward_frame_on_open_through {R : CofiniteSurfaceGroup}
    {n : ℕ} {B : PeripheralSystem R.val n} {X : Type*} [TopologicalSpace X]
    (L : X → Fin n → ℝ) (ρ : ∀ x, MarkedRepresentation B (L x))
    (hρ : Continuous (fun x => (ρ x).val)) (i : Fin n) (hL : ∀ x, 0 < L x i)
    (s : X) (Q₀ : SL(2, ℝ)) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hQ₀ : ((ρ s).val.hom (B.generator i)) ^ ε = physicalAxisTranslation Q₀ (L s i))
    (hIn : ∀ z ∈ coreDomain (ρ s).val.hom.range, 0 ≤ (Q₀⁻¹ • z).re) :
    ∃ (U : Set X) (P : X → SL(2, ℝ)), IsOpen U ∧ s ∈ U ∧ ContinuousOn P U ∧ P s = Q₀ ∧
      ∀ x ∈ U, axisSet ((ρ x).val.hom (B.generator i)) = range (conjugateAxis (P x)) ∧
        (∀ z ∈ coreDomain (ρ x).val.hom.range, 0 ≤ ((P x)⁻¹ • z).re) ∧
        ((ρ x).val.hom (B.generator i)) ^ ε = physicalAxisTranslation (P x) (L x i) := by
  let g (x : X) := (ρ x).val.hom (B.generator i)
  let a (x : X) := g x ^ ε
  have hg : Continuous g := (continuous_representation_evaluation R (B.generator i)).comp hρ
  have ha : Continuous a := by
    rcases hε with hε | hε
    · simpa only [a,hε,zpow_one] using hg
    · have hInv : Continuous (fun x => (g x)⁻¹) := hg.inv
      simpa only [a,hε,zpow_neg_one] using hInv
  have hAx (x : X) : IsAxial (a x) := by
    rcases hε with hε | hε
    · simpa only [a,hε,zpow_one] using (ρ x).property.boundary_axial i (hL x)
    · simpa only [a,hε,zpow_neg_one] using isAxial_inv ((ρ x).property.boundary_axial i (hL x))
  have hAxis (x : X) : axisSet (a x) = axisSet (g x) := by
    rcases hε with hε | hε
    · simp only [a,hε,zpow_one]
    · simp only [a,hε,zpow_neg_one,axisSet_inv]
  have hLength (x : X) : physicalLength (a x) = L x i := by
    rcases hε with hε | hε
    · simpa only [a,hε,zpow_one] using (ρ x).property.boundary_length i (hL x)
    · simpa only [a,hε,zpow_neg_one,physicalLength_inv] using
        (ρ x).property.boundary_length i (hL x)
  let A (x : X) := positiveAxialSLLift (⟨a x,hAx x⟩ : {b : PSL2 // IsAxial b})
  have hA : Continuous A := continuous_positiveAxialSLLift.comp (ha.subtype_mk _)
  obtain ⟨U,Q,hU,hs,hQ,hFrame⟩ := positive_axial_frame_continuousOn_open hA
    (positiveAxialSLLift_trace ⟨a s,hAx s⟩)
  let π : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  have hRead (x : X) (hx : x ∈ U) : a x = physicalAxisTranslation (Q x) (L x i) := by
    obtain ⟨hT,hF⟩ := hFrame x hx
    let t := traceLength (A x)
    have hEq : a x = physicalAxisTranslation (Q x) t := by
      change a x = π (Q x * diagonal t * (Q x)⁻¹)
      exact (positiveAxialSLLift_project (⟨a x,hAx x⟩ : {b : PSL2 // IsAxial b})).symm.trans
        (congrArg π hF)
    have hStep (u : ℝ) : a x • conjugateAxis (Q x) u = conjugateAxis (Q x) (u+t) := by
      rw [hEq]
      change (Q x * diagonal t * (Q x)⁻¹) • (Q x • axis u) = Q x • axis (u + t)
      simp only [mul_smul,inv_smul_smul,diagonal_axis]
    have ht : t = L x i := (psl_period_eq_translationLength (a x) (conjugateAxis (Q x))
      (isometry_conjugateAxis _) t hT hStep).trans (hLength x)
    exact ht ▸ hEq
  let C := (Q s)⁻¹ * Q₀
  have hC : (diagonal (L s i) : PSL2) = (C * diagonal (L s i) * C⁻¹ : SL(2, ℝ)) := by
    change π (diagonal (L s i)) = π (C * diagonal (L s i) * C⁻¹)
    have h₁ : a s = π (Q s) * π (diagonal (L s i)) * (π (Q s))⁻¹ := by
      have h := hRead s hs
      change a s = π (Q s * diagonal (L s i) * (Q s)⁻¹) at h
      simpa only [map_mul,map_inv] using h
    have h₂ : a s = π Q₀ * π (diagonal (L s i)) * (π Q₀)⁻¹ := by
      have h := hQ₀
      change a s = π (Q₀ * diagonal (L s i) * Q₀⁻¹) at h
      simpa only [map_mul,map_inv] using h
    calc
      _ = (π (Q s))⁻¹ * a s * π (Q s) := by rw [h₁]; group
      _ = _ := by rw [h₂]; simp only [C,map_mul,map_inv]; group
  obtain ⟨_,h01,h10⟩ := projective_axial_frame_diagonal (L s i) (L s i) (hL s) (hL s) C hC
  let P (x : X) := Q x * C
  have hP : ContinuousOn P U := hQ.mul continuousOn_const
  have hAt : P s = Q₀ := by dsimp [P,C]; group
  have hP' (x : X) (hx : x ∈ U) : a x = physicalAxisTranslation (P x) (L x i) := by
    have hc := (axial_diagonal_commute_of_offDiagonal_zero (L x i) C h01 h10).map π
    rw [hRead x hx]
    change π (Q x * diagonal (L x i) * (Q x)⁻¹) = π (P x * diagonal (L x i) * (P x)⁻¹)
    simp only [P,map_mul,map_inv,mul_inv_rev]
    calc
      _ = π (Q x) * (π (diagonal (L x i)) * π C) * (π C)⁻¹ * (π (Q x))⁻¹ := by group
      _ = _ := by rw [← hc.eq]; group
  have hLine (x : X) (hx : x ∈ U) : axisSet (g x) = range (conjugateAxis (P x)) := by
    rw [← hAxis x,hP' x hx]
    exact actual_normalized_fricke_axis_eq_range (P x) (hL x)
  obtain ⟨o,ho⟩ := (ρ s).property.core_interior_nonempty
  have hPos₀ : 0 < ((P s)⁻¹ • o).re := by
    rw [hAt]
    apply lt_of_le_of_ne (hIn o (interior_subset ho))
    intro hz
    have hWall := (ρ s).property.boundary_frontier i (hL s)
    have hO : o ∈ axisSet (g s) := by
      rw [hLine s hs,hAt]
      exact (frame_axis_iff Q₀ o).mpr hz.symm
    exact disjoint_interior_frontier.le_bot ⟨ho,hWall hO⟩
  have hPa : ContinuousAt P s := hP.continuousAt (hU.mem_nhds hs)
  have ht : Tendsto (fun x : X => (x,o)) (𝓝 s) (𝓝 (s,o)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hNear : ∀ᶠ x in 𝓝 s, o ∈ interior (coreDomain (ρ x).val.hom.range) :=
    ht.eventually (actual_fricke_core_interior_moving (fun x => (ρ x).val) hρ.continuousAt ho)
  have hPos : ∀ᶠ x in 𝓝 s, 0 < ((P x)⁻¹ • o).re :=
    (UpperHalfPlane.continuous_re.continuousAt.comp' (hPa.inv.smul continuousAt_const)).eventually
      (lt_mem_nhds hPos₀)
  obtain ⟨V,hKeep,hV,hsV⟩ := mem_nhds_iff.mp (hNear.and hPos)
  refine ⟨U ∩ V,P,hU.inter hV,⟨hs,hsV⟩,hP.mono inter_subset_left,hAt,?_⟩
  intro x hx
  have hWall : range (conjugateAxis (P x)) ⊆ frontier (coreDomain (ρ x).val.hom.range) :=
    hLine x hx.1 ▸ (ρ x).property.boundary_frontier i (hL x)
  exact ⟨hLine x hx.1,actual_inward_halfplane_from_core_point _ _ o
    (hKeep hx.2).1 hWall (hKeep hx.2).2,hP' x hx.1⟩

end WP.V5.Stage1.DisjointCarriers
