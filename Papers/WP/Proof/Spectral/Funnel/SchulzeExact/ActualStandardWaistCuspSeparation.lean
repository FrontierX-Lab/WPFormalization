import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualAttachedStandardWaist
import Papers.WP.Proof.Geometry.DirichletCompactLift
import Papers.WP.Proof.Geometry.HyperbolicDisplacementCompact

/-! The original standard waist collar, even at an arbitrary positive
waist, can be used with disjoint original cusp caps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification CyclicCoordinates
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore WP.Geometry.HyperbolicDirichlet
open WP.V5.Stage1.CoreDoubleSeam

/-- A closed transverse metric band about the actual hyperbolic axis
has compact image in the original quotient, at every positive period. -/
theorem isCompact_actual_projected_closed_waist_metric_band
    (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (R : ℝ) :
    IsCompact (OrbitSurface.projection Γ ''
      {x : ℍ | infDist x (range (hyperbolicAxis γ hγ)) ≤ R}) := by
  let l := translationLength (γ : SL(2, ℝ))
  let B := Real.sinh R
  let c := coordinates γ hγ
  let S := {x : ℍ | infDist x (range (hyperbolicAxis γ hγ)) ≤ R}
  let K := (OrbitSurface.projection Γ ∘ c.symm) '' (Icc (-B) B ×ˢ Icc 0 l)
  have hl : 0 < l := translationLength_pos γ hγ
  have hRead (x : ℍ) : x ∈ S ↔ (c x).1 ∈ Icc (-B) B := by
    change infDist x (range (hyperbolicAxis γ hγ)) ≤ R ↔ -B ≤ (c x).1 ∧ (c x).1 ≤ B
    rw [← abs_le,← Real.sinh_le_sinh,infDist_hyperbolicAxis,Real.sinh_arsinh]
  have he : OrbitSurface.projection Γ '' S = K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      let n := -toIcoDiv hl 0 (c x).2
      let y := (γ : SL(2, ℝ)) ^ n • x
      have hcy : c y = ((c x).1,(c x).2 + (n : ℝ) * l) := coordinates_zpow γ hγ n x
      have hy₀ : (c y).1 ∈ Icc (-B) B := by rw [hcy]; exact (hRead x).mp hx
      have hy₁ : (c y).2 ∈ Icc 0 l := by
        have h := toIcoMod_mem_Ico hl 0 (c x).2
        rw [hcy]
        exact Ico_subset_Icc_self (by simpa [n,toIcoMod,zsmul_eq_mul,sub_eq_add_neg] using h)
      refine ⟨c y,⟨hy₀,hy₁⟩,?_⟩
      rw [Function.comp_apply,c.symm_apply_apply]
      change OrbitSurface.projection Γ ((γ ^ n : Γ) • x) = _
      exact OrbitSurface.projection_smul Γ (γ ^ n) x
    · rintro _ ⟨y,hy,rfl⟩
      refine ⟨c.symm y,(hRead _).mpr ?_,rfl⟩
      rw [c.apply_symm_apply]
      exact hy.1
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).image
    ((OrbitSurface.continuous_projection Γ).comp c.symm.continuous)

private theorem finite_positive_lower_bound {ι : Type*} (F : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ F, 0 < a i) : ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ i ∈ F, δ ≤ a i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
  | @insert i F hi hF =>
    obtain ⟨δ,hδ,hδ₁,hBound⟩ := hF (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    let b := min δ (a i)
    refine ⟨b,lt_min hδ (ha i (Finset.mem_insert_self i F)),
      (min_le_left _ _).trans hδ₁,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hBound j hj)

set_option maxHeartbeats 1000000 in
-- The compact Dirichlet lift is compared to all actual finite deck movers.
/-- At sufficiently small displacement, no nontrivial original deck
transformation moves any lift of an actual compact set. -/
theorem exists_actual_compact_uniform_minimum_displacement
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) :
    ∃ δ > (0 : ℝ), ∀ x : ℍ, OrbitSurface.projection Γ x ∈ K →
      ∀ g : Γ, g ≠ 1 → δ ≤ dist x ((g : SL(2, ℝ)) • x) := by
  classical
  let o := UpperHalfPlane.I
  let L := dirichletLift Γ o K
  have hL : IsCompact L := isCompact_dirichletLift Γ o K hK
  by_cases hEmpty : L = ∅
  · refine ⟨1,zero_lt_one,?_⟩
    intro x hx
    rw [← projection_image_dirichletLift Γ o K] at hx
    change OrbitSurface.projection Γ x ∈ OrbitSurface.projection Γ '' L at hx
    rw [hEmpty,image_empty] at hx
    exact False.elim hx
  have hNon : L.Nonempty := nonempty_iff_ne_empty.mpr hEmpty
  obtain ⟨R,hR⟩ := hL.isBounded.subset_closedBall o
  let Q := {g : Γ | dist o ((g : SL(2, ℝ)) • o) ≤ 2 * R + 1}
  have hFin : Q.Finite := finite_bounded_deck_displacement Γ o (2 * R + 1)
  let E := hFin.toFinset
  let F := E.filter (fun g => g ≠ 1)
  have hMin (g : Γ) : ∃ y ∈ L, ∀ x ∈ L, dist y ((g : SL(2, ℝ)) • y) ≤
      dist x ((g : SL(2, ℝ)) • x) := by
    obtain ⟨y,hy,hm⟩ := hL.exists_isMinOn hNon
      (continuous_id.dist (continuous_const_smul (g : SL(2, ℝ)))).continuousOn
    exact ⟨y,hy,fun x hx => hm hx⟩
  choose x₀ hx₀ hArgmin using hMin
  let a (g : Γ) := dist (x₀ g) ((g : SL(2, ℝ)) • x₀ g)
  have ha (g : Γ) (hg : g ∈ F) : 0 < a g := by
    have hNe := (Finset.mem_filter.mp hg).2
    apply dist_pos.mpr
    intro hFix
    exact hNe (IsCancelSMul.right_cancel _ _ _ (hFix.symm.trans (one_smul Γ (x₀ g)).symm))
  obtain ⟨δ,hδ,hδ₁,hBound⟩ := finite_positive_lower_bound F a ha
  have hUniform (x : ℍ) (hx : x ∈ L) (g : Γ) (hg : g ≠ 1) :
      δ ≤ dist x ((g : SL(2, ℝ)) • x) := by
    by_cases hMove : dist x ((g : SL(2, ℝ)) • x) ≤ 1
    · have hDiv := (isometry_smul ℍ (g : SL(2, ℝ))).dist_eq x o
      have hxo : dist x o ≤ R := mem_closedBall.mp (hR hx)
      have hox : dist o x ≤ R := by rwa [dist_comm]
      have hG : dist ((g : SL(2, ℝ)) • x) ((g : SL(2, ℝ)) • o) ≤ R := hDiv.le.trans hxo
      have hQ : g ∈ Q := by
        change dist o ((g : SL(2, ℝ)) • o) ≤ 2 * R + 1
        calc
          _ ≤ dist o x + dist x ((g : SL(2, ℝ)) • o) := dist_triangle _ _ _
          _ ≤ dist o x +
              (dist x ((g : SL(2, ℝ)) • x) + dist ((g : SL(2, ℝ)) • x) ((g : SL(2, ℝ)) • o)) :=
            add_le_add (le_refl _) (dist_triangle _ _ _)
          _ ≤ R + (1 + R) := add_le_add hox (add_le_add hMove hG)
          _ = _ := by ring
      have hE : g ∈ E := hFin.mem_toFinset.mpr hQ
      exact (hBound g (Finset.mem_filter.mpr ⟨hE,hg⟩)).trans (hArgmin g x hx)
    · exact hδ₁.trans (le_of_not_ge hMove)
  refine ⟨δ,hδ,?_⟩
  intro x hx g hg
  rw [← projection_image_dirichletLift Γ o K] at hx
  obtain ⟨y,hy,hProj⟩ := hx
  obtain ⟨t,ht⟩ := (OrbitSurface.projection_eq_iff Γ y x).mp hProj
  have ht' : (t : SL(2, ℝ)) • y = x := ht
  let b := t⁻¹ * g * t
  have hb : b ≠ 1 := by
    intro h
    have he : g = t * b * t⁻¹ := by dsimp only [b]; group
    rw [h,mul_one,mul_inv_cancel] at he
    exact hg he
  have h := hUniform y hy b hb
  rw [← (isometry_smul ℍ (t : SL(2, ℝ))).dist_eq] at h
  simpa only [b,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,smul_inv_smul,ht'] using h

/-- The entire actual exterior together with any standard inward waist
radius is disjoint from sufficiently deep original cusp caps. -/
theorem exists_actual_standard_waist_disjoint_parabolic_caps
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (hB : IsCompact (boundary Γ C)) (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis γ hγ) = i.val) (R : ℝ) :
    ∃ e > (0 : ℝ), e < 1 / 4 ∧ Disjoint
      (OrbitSurface.projection Γ '' (wallOutside C o ho i ∪ {x : ℍ | infDist x i.val < R}))
      (parabolicThinPart Γ e) := by
  obtain ⟨e₀,he₀,he₀Q,_,_,hInside⟩ :=
    finite_area_convex_core_parabolic_truncation Γ C hInv hc hconv hgeo o ho hB hArea
  let K := OrbitSurface.projection Γ '' {x : ℍ | infDist x i.val ≤ R}
  have hK : IsCompact K := by
    dsimp only [K]
    rw [← hi]
    exact isCompact_actual_projected_closed_waist_metric_band Γ γ hγ R
  obtain ⟨δ,hδ,hSep⟩ := exists_actual_compact_uniform_minimum_displacement Γ K hK
  let e := min e₀ (δ / 2)
  have he : 0 < e := lt_min he₀ (by positivity)
  have he₁ : e ≤ e₀ := min_le_left _ _
  have he₂ : 2 * e ≤ δ := by
    have h : e ≤ δ / 2 := min_le_right _ _
    linarith
  refine ⟨e,he,he₁.trans_lt he₀Q,?_⟩
  have hThin : parabolicThinPart Γ e ⊆ parabolicThinPart Γ e₀ := by
    rintro q ⟨x,hx,g,hne,htr,hMove⟩
    exact ⟨x,hx,g,hne,htr,hMove.trans_le (by linarith)⟩
  rw [image_union]
  apply disjoint_union_left.mpr
  refine ⟨?_,?_⟩
  · rw [image_wallOutside_eq_of_single_core_boundary Γ C hInv hc hconv hgeo o ho hOne i]
    exact disjoint_compl_left.mono_right (hThin.trans (hInside.trans interior_subset))
  · apply disjoint_left.mpr
    rintro q ⟨y,hy,hQ⟩ ⟨x,hx,g,hne,_,hMove⟩
    have hy' : infDist y i.val < R := hy
    have hKx : OrbitSurface.projection Γ x ∈ K := ⟨y,hy'.le,hQ.trans hx.symm⟩
    exact not_lt_of_ge (he₂.trans (hSep x hKx g hne)) hMove

end WP.V5.Spectral.SchulzeExact
