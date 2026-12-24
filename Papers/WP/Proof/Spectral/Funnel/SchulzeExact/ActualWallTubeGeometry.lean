import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOneFunnelAnnuli
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalMeasuredDisplacementEnd
import Papers.WP.Proof.Geometry.HyperbolicDisplacementCoordinates
import Papers.WP.Proof.Geometry.PowerAxisRange
import Papers.WP.Proof.Geometry.HyperbolicMetric

/-! Actual narrow displacement tubes meet no exterior halfplane across a
different lift of a unique physical convex-core wall. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification CyclicCoordinates
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore WP.Geometry.HyperbolicCollar

private theorem actual_hyperbolic_ball_preconnected (x : ℍ) (r : ℝ) :
    IsPreconnected (ball x r) := by
  let e : ℍ → ℂ := UpperHalfPlane.coe
  have hPre : IsPreconnected (e '' ball x r) := by
    rw [show e '' ball x r = ball ↑(x.center r) (x.im * Real.sinh r)
      from UpperHalfPlane.image_coe_ball x r]
    exact isPreconnected_ball
  have hE := UpperHalfPlane.isOpenEmbedding_coe
  have h := hPre.preimage_of_isOpenMap hE.injective (show IsOpenMap e from hE.isOpenMap)
      (image_subset_range e (ball x r))
  rwa [Set.preimage_image_eq _ hE.injective] at h

/-- From the actual open side, distance to its wall is bounded by distance
to every point outside that side. -/
theorem infDist_wall_le_dist_of_crossing
    (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
    {x y : ℍ} (hx : x ∈ wallOutside C o ho i) (hy : y ∉ wallOutside C o ho i) :
    infDist x i.val ≤ dist x y := by
  let U := wallOutside C o ho i
  have hU := isOpen_wallOutside C o ho i
  by_contra! hDist
  let r := (dist x y + infDist x i.val) / 2
  have hr : 0 < r := by dsimp [r]; linarith [dist_nonneg (x := x) (y := y)]
  have hxB : x ∈ ball x r := mem_ball_self hr
  have hyB : y ∈ ball x r := by rw [mem_ball,dist_comm]; dsimp [r]; linarith
  have hAvoid : ball x r ⊆ (frontier U)ᶜ := by
    intro z hz hf
    have hf' : z ∈ i.val := (wallOutside_frontier C o ho i).subset hf
    have h1 := infDist_le_dist_of_mem hf' (x := x)
    have h2 : dist x z < r := by rwa [dist_comm,← mem_ball]
    dsimp [r] at h2
    linarith
  have hUnion : (frontier U)ᶜ = U ∪ interior Uᶜ := by
    rw [compl_frontier_eq_union_interior,hU.interior_eq]
  rw [hUnion] at hAvoid
  have hDis : U ∩ interior Uᶜ = ∅ :=
    disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_right interior_subset)
  have hSplit := (isPreconnected_iff_subset_of_disjoint.mp
    (actual_hyperbolic_ball_preconnected x r)) U (interior Uᶜ) hU isOpen_interior hAvoid
    (by rw [hDis,inter_empty])
  rcases hSplit with h | h
  · exact hy (h hyB)
  · exact (show x ∈ Uᶜ from interior_subset (h hxB)) hx

/-- At equal lengths, actual hyperbolic displacement is monotone in
distance to the corresponding complete axis. -/
theorem actual_hyperbolic_displacement_le_of_equal_length
    (A B : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (hB : 2 < |Matrix.trace B.val|)
    (hLen : translationLength A = translationLength B) (x : ℍ)
    (hDist : infDist x (range (hyperbolicAxis A hA)) ≤ infDist x (range (hyperbolicAxis B hB))) :
    dist x (A • x) ≤ dist x (B • x) := by
  rw [infDist_hyperbolicAxis,infDist_hyperbolicAxis] at hDist
  have hAbs := Real.sinh_le_sinh.mpr hDist
  rw [Real.sinh_arsinh,Real.sinh_arsinh] at hAbs
  have hSq : (coordinates A hA x).1 ^ 2 ≤ (coordinates B hB x).1 ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (coordinates A hA x).1) hAbs 2
    rwa [sq_abs,sq_abs] at h
  have hCosh : Real.cosh (dist x (A • x)) ≤ Real.cosh (dist x (B • x)) := by
    rw [cosh_hyperbolic_displacement A hA,cosh_hyperbolic_displacement B hB,hLen]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hSq
      (sub_nonneg.mpr (Real.one_le_cosh _)))
  simpa only [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.mp hCosh

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Every physical wall is an actual deck translate of a chosen wall when
the original projected boundary has one component. -/
theorem unique_actual_wall_is_translate
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1) (i j : BoundaryWall C) :
    ∃ g : Γ, wallTranslate Γ C hInv g i = j := by
  let P := wallFrame C o ho j
  let q : ℍ := ⟨⟨-1,1⟩,by norm_num⟩
  let x := P • q
  have hx : x ∈ wallOutside C o ho j := by
    change (P⁻¹ • (P • q)).re < 0
    rw [inv_smul_smul]
    change (-1 : ℝ) < 0
    norm_num
  have hNot : OrbitSurface.projection Γ x ∈ (imageDomain Γ C)ᶜ := by
    intro h
    have hCore : x ∈ C := by rw [← preimage_imageDomain Γ C hInv]; exact h
    exact disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho j) hx hCore
  rw [← image_wallOutside_eq_of_single_core_boundary Γ C hInv hc hconv hgeo o ho hOne i] at hNot
  obtain ⟨y,hy,hEq⟩ := hNot
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ y x).mp hEq
  have hOther : x ∈ wallOutside C o ho (wallTranslate Γ C hInv g i) :=
    hg ▸ (wallOutside_covariant Γ C hInv hconv o ho g i y).mpr hy
  refine ⟨g,?_⟩
  by_contra hne
  exact disjoint_left.mp (wallOutside_pairwise_disjoint C hc hconv hgeo o ho hne) hOther hx

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Every integer power of the actual hyperbolic primitive period fixes
the entire wall carried by that period. -/
theorem actual_wallTranslate_primitive_power
    (C : Set ℍ) (hInv : Invariant Γ C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (i : BoundaryWall C)
    (hi : range (hyperbolicAxis γ hγ) = i.val) (n : ℤ) :
    wallTranslate Γ C hInv (γ ^ n) i = i := by
  apply Subtype.ext
  let A := (γ : SL(2, ℝ))
  change (fun z : ℍ => ((γ ^ n : Γ) : SL(2, ℝ)) • z) '' i.val = i.val
  rw [Subgroup.coe_zpow,← hi,← range_comp]
  have hShift (t : ℝ) : A ^ n • hyperbolicAxis A hγ t =
      hyperbolicAxis A hγ (t + (n : ℝ) * translationLength A) :=
    PrimitiveRoots.zpow_smul_axis A _ _ (hyperbolicAxis_translates A hγ) n t
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    change A ^ n • hyperbolicAxis A hγ t ∈ range (hyperbolicAxis A hγ)
    rw [hShift]
    exact mem_range_self _
  · rintro ⟨t,rfl⟩
    refine ⟨t - (n : ℝ) * translationLength A,?_⟩
    change A ^ n • hyperbolicAxis A hγ (t - (n : ℝ) * translationLength A) = _
    rw [hShift,sub_add_cancel]

/-- A point in the actual narrow displacement tube which is already outside
the core lies on the exterior side at that same literal marked axis. -/
theorem actual_narrow_waist_tube_outside_eq
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g ^ k ≠ γ)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis γ hγ) = i.val)
    (ε : ℝ) (hε : ε ≤ 1 / 4) {x : ℍ} (hx : x ∈ displacementRegion γ ε) (hxC : x ∉ C) :
    x ∈ wallOutside C o ho i := by
  obtain ⟨j,hj⟩ := outside_covered_by_walls C hc hgeo o ho x hxC
  obtain ⟨g,hg⟩ := unique_actual_wall_is_translate Γ C hInv hc hconv hgeo o ho hOne i j
  let A := (γ : SL(2, ℝ))
  let B := (g : SL(2, ℝ)) * A * (g : SL(2, ℝ))⁻¹
  have hB : 2 < |Matrix.trace B.val| := by
    change 2 < |Matrix.trace ((g : SL(2, ℝ)) * A * (g : SL(2, ℝ))⁻¹).val|
    rw [trace_conjugate A (g : SL(2, ℝ))]
    exact hγ
  have hAxis : range (hyperbolicAxis B hB) = j.val := by
    rw [range_hyperbolicAxis_conjugate A (g : SL(2, ℝ)) hγ hB, ← hg]
    change range (fun t => (g : SL(2, ℝ)) • hyperbolicAxis A hγ t) =
      (fun z : ℍ => (g : SL(2, ℝ)) • z) '' i.val
    rw [← hi, ← range_comp]
    rfl
  have hDist : infDist x (range (hyperbolicAxis B hB)) ≤
      infDist x (range (hyperbolicAxis A hγ)) := by
    rw [hAxis,hi]
    apply (le_infDist (by
      rw [← hi]
      exact range_nonempty _)).mpr
    intro y hy
    have hyC : y ∈ C := hc.frontier_subset (i.property.choose_spec.2 hy)
    exact infDist_wall_le_dist_of_crossing C o ho j hj
      (fun h => disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho j) h hyC)
  have hLess := actual_hyperbolic_displacement_le_of_equal_length B A hB hγ
      (translationLength_conjugate A (g : SL(2, ℝ))) x hDist
  have hX : (g : SL(2, ℝ))⁻¹ • x ∈ displacementRegion A ε := by
    change dist ((g : SL(2, ℝ))⁻¹ • x) (A • ((g : SL(2, ℝ))⁻¹ • x)) < 2 * ε
    rw [← conjugate_displacement A (g : SL(2, ℝ)) x]
    exact hLess.trans_lt hx
  obtain ⟨n,hn⟩ := hyperbolic_displacement_identification_is_power Γ γ hγ hPrim ε hε g
    ((g : SL(2, ℝ))⁻¹ • x) hX (by simpa only [smul_inv_smul] using hx)
  have hWaist : wallTranslate Γ C hInv g i = i := by
    rw [hn]
    exact actual_wallTranslate_primitive_power Γ C hInv γ hγ i hi n
  have he : j = i := hg.symm.trans hWaist
  exact he ▸ hj

end WP.V5.Spectral.SchulzeExact
