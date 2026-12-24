import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FunnelCoverArea
import Papers.WP.Proof.Local.FunnelMover.Frontier
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Periods

/-! An actual component outside the compact-boundary convex core identifies
with an open side of the complete quotient by its own primitive generator. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Local.FunnelConfinement WP.V5.Local.FunnelMover
open WP.V5.Stage1.CompactCoreBoundary WP.V5.Stage1.CyclicMetric
open WP.V5.Stage1.CylinderCompact WP.V5.Stage1.CylinderCalibration

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem quarterTurn_inv_negative_iff (z : ℍ) :
    (quarterTurn⁻¹ • z).re < 0 ↔ 0 < z.re := by
  have h00 : quarterTurn⁻¹ 0 0 = 0 := by rw [quarterTurn_inv_val]; rfl
  have h11 : quarterTurn⁻¹ 1 1 = 0 := by rw [quarterTurn_inv_val]; rfl
  obtain ⟨he, hp⟩ := antidiagonal_re quarterTurn⁻¹ h00 h11 z
  rw [he, div_lt_iff₀ hp, zero_mul, neg_lt_zero]

private theorem wall_eq_signed_normalized_radius (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|)
    (hAxis : range (conjugateAxis (conjugator g hg)) = i.val) :
    ∃ sign : ℝ, sign ≠ 0 ∧ wallOutside C o ho i =
      {z : ℍ | 0 < sign * waistRadius (normalizedPoint g hg z)} := by
  let P := wallFrame C o ho i
  let Q := conjugator g hg
  have hp : 0 < (P⁻¹ • o).re := (wallFrame_spec C o ho i).2
  have hP : range (conjugateAxis P) = i.val := (wallFrame_spec C o ho i).1
  have hNZ : (Q⁻¹ • o).re ≠ 0 := fun he =>
    disjoint_interior_frontier.le_bot ⟨ho, i.property.choose_spec.2
      (hAxis ▸ (frame_axis_iff Q o).mpr he)⟩
  rcases lt_or_gt_of_ne hNZ with hneg | hpos
  · refine ⟨1, one_ne_zero, ?_⟩
    have hQ' : range (conjugateAxis (Q * quarterTurn)) = i.val :=
      (WP.Geometry.HyperbolicCollar.range_conjugateAxis_quarterTurn Q).trans hAxis
    have hoQ' : 0 < ((Q * quarterTurn)⁻¹ • o).re := by
      rw [mul_inv_rev, mul_smul]
      exact quarterTurn_inv_positive _ hneg
    ext z
    change (P⁻¹ • z).re < 0 ↔ 0 < 1 * waistRadius (normalizedPoint g hg z)
    rw [same_axis_positive_negative_iff P (Q * quarterTurn) (hP.trans hQ'.symm) o hp hoQ',
      mul_inv_rev, mul_smul, quarterTurn_inv_negative_iff, one_mul, waistRadius,
      Real.arsinh_pos_iff]
    exact (div_pos_iff_of_pos_right (normalizedPoint g hg z).im_pos).symm
  · refine ⟨-1, by norm_num, ?_⟩
    ext z
    change (P⁻¹ • z).re < 0 ↔ 0 < -1 * waistRadius (normalizedPoint g hg z)
    rw [same_axis_positive_negative_iff P Q (hP.trans hAxis.symm) o hp hpos,
      neg_one_mul, neg_pos, waistRadius, Real.arsinh_neg_iff]
    let u := normalizedPoint g hg z
    change u.re < 0 ↔ u.re / u.im < 0
    rw [div_lt_iff₀ u.im_pos, zero_mul]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- A lift component of an actual exterior component is the original
upstairs exterior component. No relabeling of the subgroup is used. -/
theorem actual_exterior_lift_component (C : Set ℍ) (hInv : Invariant Γ C) (x : ℍ) (hx : x ∉ C) :
    connectedComponentIn (OrbitSurface.projection Γ ⁻¹'
      connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x)) x =
      connectedComponentIn Cᶜ x := by
  let F := connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x)
  have hPre : (OrbitSurface.projection Γ) ⁻¹' (imageDomain Γ C)ᶜ = Cᶜ := by
    rw [preimage_compl, preimage_imageDomain Γ C hInv]
  have hF : OrbitSurface.projection Γ ⁻¹' F ⊆ Cᶜ :=
    hPre ▸ preimage_mono (connectedComponentIn_subset _ _)
  refine (connectedComponentIn_mono x hF).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show x ∈ Cᶜ from hx)) ?_)
  have him : IsPreconnected (OrbitSurface.projection Γ '' connectedComponentIn Cᶜ x) :=
    isPreconnected_connectedComponentIn.image _ (OrbitSurface.continuous_projection Γ).continuousOn
  have hs : OrbitSurface.projection Γ '' connectedComponentIn Cᶜ x ⊆
      (imageDomain Γ C)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    change z ∈ OrbitSurface.projection Γ ⁻¹' (imageDomain Γ C)ᶜ
    rw [hPre]
    exact connectedComponentIn_subset Cᶜ x hz
  exact fun z hz => him.subset_connectedComponentIn
    (mem_image_of_mem _ (mem_connectedComponentIn (show x ∈ Cᶜ from hx))) hs (mem_image_of_mem _ hz)

/-- The original exterior component has its actual least positive wall
generator, and its entire lift is the appropriate strict side of that
generator's canonical cylinder. -/
theorem actual_core_funnel_model_with_primitive (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (o : ℍ) (ho : o ∈ interior C)
    (x : ℍ) (hx : x ∉ C) :
    let F := connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x)
    let H := componentGroup Γ F x
    ∃ (γ : Γ) (hg : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
        (hH : H = Subgroup.zpowers (γ : SL(2, ℝ))) (sign : ℝ),
      sign ≠ 0 ∧ (∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ) ∧
      range (conjugateAxis (conjugator (γ : SL(2, ℝ)) hg)) =
        frontier (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x) ∧
      actualCyclicFunnel H (γ : SL(2, ℝ)) hg hH sign =
        OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x := by
  let F := connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x)
  let H := componentGroup Γ F x
  obtain ⟨i, _hi, hWall⟩ := exists_root_component_wall C hc hconv hgeo o ho x hx
  have hW : connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x = wallOutside C o ho i :=
    (actual_exterior_lift_component Γ C hInv x hx).trans hWall
  let P := wallFrame C o ho i
  have hP : range (conjugateAxis P) = i.val := (wallFrame_spec C o ho i).1
  obtain ⟨period, γ, hperiod, _, hγ, hPrim, hGen⟩ :=
    boundary_axis_generator_of_boundaryCompact Γ C hInv hc hgeo hB P
      (hP ▸ i.property.choose_spec.2)
  let g := (γ : SL(2, ℝ))
  have hg : 2 < |Matrix.trace g.val| :=
    AxisClassification.hyperbolic_of_positive_axis g _ (isometry_conjugateAxis P)
      period hperiod.1.2 hγ
  obtain ⟨shift, hShift⟩ := Uniqueness.axis_eq_shift g hg _ (isometry_conjugateAxis P)
    period hperiod.1.2 hγ
  have hAxis : range (conjugateAxis (conjugator g hg)) = i.val := by
    rw [← hP]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t - shift, ?_⟩
      rw [hShift, sub_add_cancel]
      rfl
    · rintro ⟨t, rfl⟩
      exact ⟨t + shift, (hShift t).symm⟩
  obtain ⟨sign, hsign, hSide⟩ := wall_eq_signed_normalized_radius C o ho i g hg hAxis
  have hH : H = Subgroup.zpowers g := by
    ext a
    constructor
    · intro ha
      obtain ⟨η, hη, rfl⟩ := Subgroup.mem_map.mp ha
      change (fun z : ℍ => (η : SL(2, ℝ)) • z) '' connectedComponentIn
        (OrbitSurface.projection Γ ⁻¹' F) x = _ at hη
      rw [hW] at hη
      have hFront := (Homeomorph.smul (η : SL(2, ℝ))).image_frontier (wallOutside C o ho i)
      change (fun z : ℍ => (η : SL(2, ℝ)) • z) '' frontier (wallOutside C o ho i) =
        frontier ((fun z : ℍ => (η : SL(2, ℝ)) • z) '' wallOutside C o ho i) at hFront
      rw [hη, frontier_wallOutside] at hFront
      have ha' : ∀ t, (η : SL(2, ℝ)) • conjugateAxis P t ∈ range (conjugateAxis P) := by
        intro t
        rw [hP, ← hFront]
        exact mem_image_of_mem _ (hP ▸ mem_range_self t)
      obtain ⟨n, hn⟩ := (hGen η).mp ha'
      exact Subgroup.mem_zpowers_iff.mpr ⟨n, (congrArg Subtype.val hn).symm⟩
    · intro ha
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      refine Subgroup.mem_map.mpr ⟨γ ^ n, ?_, rfl⟩
      change (fun z : ℍ => g ^ n • z) '' connectedComponentIn
        (OrbitSurface.projection Γ ⁻¹' F) x = _
      rw [hW, hSide]
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        change 0 < sign * waistRadius (normalizedPoint g hg (g ^ n • w))
        rwa [normalized_generator_radius]
      · intro hz
        refine ⟨g ^ (-n) • z, ?_, ?_⟩
        · change 0 < sign * waistRadius (normalizedPoint g hg (g ^ (-n) • z))
          rwa [normalized_generator_radius]
        · rw [zpow_neg]
          exact smul_inv_smul (g ^ n) z
  refine ⟨γ, hg, hH, sign, hsign, hPrim, ?_, ?_⟩
  · rwa [hW, frontier_wallOutside]
  rw [hW, hSide]
  ext q
  constructor
  · intro hq
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective H q
    exact ⟨z, hq, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact hz

/-- The original exterior component has its actual least positive wall
generator, and its entire lift is the appropriate strict side of that
generator's canonical cylinder. -/
theorem actual_core_funnel_model_with_axis (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (o : ℍ) (ho : o ∈ interior C)
    (x : ℍ) (hx : x ∉ C) :
    let F := connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x)
    let H := componentGroup Γ F x
    ∃ (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|) (hH : H = Subgroup.zpowers g) (sign : ℝ),
      sign ≠ 0 ∧
      range (conjugateAxis (conjugator g hg)) =
        frontier (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x) ∧
      actualCyclicFunnel H g hg hH sign =
        OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x := by
  obtain ⟨γ, hg, hH, sign, hsign, _, hAxis, hFunnel⟩ :=
    actual_core_funnel_model_with_primitive Γ C hInv hc hconv hgeo hB o ho x hx
  exact ⟨γ, hg, hH, sign, hsign, hAxis, hFunnel⟩

/-- The complete original open funnel in the genuine cyclic component cover. -/
theorem actual_core_funnel_model (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (o : ℍ) (ho : o ∈ interior C)
    (x : ℍ) (hx : x ∉ C) :
    let F := connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x)
    let H := componentGroup Γ F x
    ∃ (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|) (hH : H = Subgroup.zpowers g) (sign : ℝ),
      sign ≠ 0 ∧ actualCyclicFunnel H g hg hH sign =
        OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F) x := by
  obtain ⟨g, hg, hH, sign, hs, _, hSide⟩ :=
    actual_core_funnel_model_with_axis Γ C hInv hc hconv hgeo hB o ho x hx
  exact ⟨g, hg, hH, sign, hs, hSide⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
