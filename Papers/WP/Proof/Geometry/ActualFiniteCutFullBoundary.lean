import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge Axial ConvexDomain WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet

/-- A genuine weak half-ball is in the closure of its strict half-ball whenever a
strict point is present. The line points are recovered by actual affine segments. -/
lemma weak_halfball_subset_closure_strict (f : ℂ →ᴬ[ℝ] ℝ) (v w : ℂ) (r : ℝ)
    (hv : v ∈ ball w r) (hfv : f v < 0) :
    ball w r ∩ {x | f x ≤ 0} ⊆ closure (ball w r ∩ {x | f x < 0}) := by
  rintro x ⟨hx, hfx⟩
  have hseg : openSegment ℝ x v ⊆ ball w r ∩ {y | f y < 0} := by
    rintro y ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨(convex_ball w r) hx hv ha.le hb.le hab, ?_⟩
    have he := Convex.combo_affine_apply (f := f.toAffineMap) (x := x) (y := v) hab
    change f (a • x + b • v) = a * f x + b * f v at he
    change f (a • x + b • v) < 0
    rw [he]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha.le hfx)
      (mul_neg_of_pos_of_neg hb hfv)
  exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ x v))

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ]

/-- The orientation is chosen by the actual component base point, and is strict throughout U. -/
lemma component_oriented_strict (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ) (hc : c ∈ F) (γ : Δ) :
    ∀ u ∈ cutComponent Δ F z,
      centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c γ)) (klein z) (klein u) < 0 := by
  let f := centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c γ)) (klein z)
  have hneg : f (klein z) < 0 := centerOrientedAffine_neg _ _
    (component_lineForm_ne_zero Δ F z c hc γ z (mem_cutComponent Δ F z hz))
  have hn (u : ℍ) (hu : u ∈ cutComponent Δ F z) : f (klein u) ≠ 0 := by
    intro he
    exact component_lineForm_ne_zero Δ F z c hc γ u hu ((centerOrientedAffine_zero _ _ _).mp he)
  intro u hu
  have hh := same_strict_sign isPreconnected_connectedComponentIn (fun v => f (klein v))
    (f.continuous.comp continuous_klein).continuousOn hn z u (mem_cutComponent Δ F z hz) hu
  rcases hh with ⟨hpos, _⟩ | ⟨_, hlt⟩
  · exact (hneg.not_gt hpos).elim
  · exact hlt

/-- The same genuine oriented supporting half-plane contains the entire original closure. -/
lemma pieceDomain_oriented_nonpos (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ) (hc : c ∈ F) (γ : Δ) :
    ∀ u ∈ pieceDomain Δ F z,
      centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c γ)) (klein z) (klein u) ≤ 0 := by
  let f := centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c γ)) (klein z)
  exact closure_minimal (fun u hu => (component_oriented_strict Δ F z hz c hc γ u hu).le)
    (isClosed_le (f.continuous.comp continuous_klein) continuous_const)

variable [DiscreteTopology Δ]

/-- The actual cut arrangement supplies full strict/closed half-plane charts for U and C_U,
with the same original lift, center and Klein chart; no boundary chart is assumed. -/
theorem pieceDomain_full_halfplane_germ (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (x : ℍ) (hx : x ∈ frontier (pieceDomain Δ F z)) :
    ∃ (c : Classes.Primitive Δ) (γ : Δ) (r : ℝ), c ∈ F ∧ 0 < r ∧
      x ∈ range (conjugateAxis (liftFrame Δ c γ)) ∧
      let f := centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c γ)) (klein z)
      f (klein z) < 0 ∧
      ∀ w ∈ ball (klein x) r,
        (w ∈ klein '' cutComponent Δ F z ↔ f w < 0) ∧
        (w ∈ klein '' pieceDomain Δ F z ↔ f w ≤ 0) := by
  have hxcut := pieceDomain_frontier_subset_cut Δ F z hz hx
  obtain ⟨c, γ, R, hc, hR, he⟩ := cut_normalized_line_germ Δ F hs hd x hxcut
  have hxline : x ∈ range (conjugateAxis (liftFrame Δ c γ)) :=
    (he.subset ⟨mem_ball_self hR, hxcut⟩).2
  let f := centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c γ)) (klein z)
  have hneg := component_oriented_strict Δ F z hz c hc γ
  have hkopen := klein_chart_openEmbedding.isOpenMap (ball x R) isOpen_ball
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hkopen.mem_nhds ⟨x, mem_ball_self hR, rfl⟩)
  let A := ball (klein x) r ∩ {w | f w < 0}
  have hA : Convex ℝ A := (convex_ball _ _).inter
    ((convex_Iio (0 : ℝ)).affine_preimage f.toAffineMap)
  have hArange : A ⊆ range klein := fun w hw => image_subset_range _ _ (hb hw.1)
  have hpre : IsPreconnected (klein ⁻¹' A) := hA.isPreconnected.preimage_of_isOpenMap
    klein_injective klein_chart_openEmbedding.isOpenMap hArange
  have hsub : klein ⁻¹' A ⊆ cutOpen Δ F := by
    intro y hy hcut
    obtain ⟨v, hv, hve⟩ := hb hy.1
    have heq := klein_injective hve
    subst v
    have hyline := (he.subset ⟨hv, hcut⟩).2
    have hfzero : f (klein y) = 0 := (centerOrientedAffine_zero _ _ _).mpr
      ((boundaryAxisAffine_zero_iff _ y).mpr hyline)
    exact (ne_of_lt hy.2) hfzero
  have hxcl : klein x ∈ closure (klein '' cutComponent Δ F z) :=
    mem_closure_image continuous_klein.continuousAt
      ((pieceDomain_closed Δ F z).frontier_subset hx)
  obtain ⟨v, hvB, u, hu, rfl⟩ :=
    mem_closure_iff.mp hxcl (ball (klein x) r) isOpen_ball (mem_ball_self hr)
  have huA : klein u ∈ A := ⟨hvB, hneg u hu⟩
  have hall : klein ⁻¹' A ⊆ cutComponent Δ F z := by
    intro y hy
    have hm := hpre.subset_connectedComponentIn huA hsub hy
    change y ∈ cutComponent Δ F u at hm
    rw [← cutComponent_eq_of_mem Δ F z u hu] at hm
    exact hm
  have hAimage : A ⊆ klein '' cutComponent Δ F z := by
    intro w hw
    obtain ⟨y, _, hy⟩ := hb hw.1
    refine ⟨y, hall ?_, hy⟩
    change klein y ∈ A
    rwa [hy]
  refine ⟨c, γ, r, hc, hr, hxline, hneg z (mem_cutComponent Δ F z hz), ?_⟩
  intro w hw
  constructor
  · constructor
    · rintro ⟨y, hy, rfl⟩
      exact hneg y hy
    · intro hfw
      exact hAimage ⟨hw, hfw⟩
  · constructor
    · rintro ⟨y, hy, rfl⟩
      exact pieceDomain_oriented_nonpos Δ F z hz c hc γ y hy
    · intro hfw
      have hwcl := closure_mono hAimage
        (weak_halfball_subset_closure_strict f (klein u) (klein x) r hvB (hneg u hu) ⟨hw, hfw⟩)
      obtain ⟨y, _, hy⟩ := hb hw
      refine ⟨y, ?_, hy⟩
      rw [pieceDomain_eq_preimage_klein_closure]
      change klein y ∈ closure (klein '' cutComponent Δ F z)
      rwa [hy]

/-- The previously proved subset germ is now a genuine equality with the full original line. -/
theorem pieceDomain_locallyGeodesicBoundary (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) : LocallyGeodesicBoundary (pieceDomain Δ F z) := by
  intro x hx
  obtain ⟨c, γ, r, hc, hr, _, _, hg⟩ :=
    pieceDomain_full_halfplane_germ Δ F hs hd z hz x hx
  let P := liftFrame Δ c γ
  let f := centerOrientedAffine (boundaryAxisAffine P) (klein z)
  refine ⟨P, klein ⁻¹' ball (klein x) r, isOpen_ball.preimage continuous_klein,
    mem_ball_self hr, ?_⟩
  ext y
  constructor
  · rintro ⟨hyB, hyF⟩
    have hyC := (pieceDomain_closed Δ F z).frontier_subset hyF
    have hle := (hg (klein y) hyB).2.mp ⟨y, hyC, rfl⟩
    have hzero : f (klein y) = 0 := by
      by_contra hne
      have hlt : f (klein y) < 0 := lt_of_le_of_ne hle hne
      obtain ⟨v, hv, he⟩ := (hg (klein y) hyB).1.mpr hlt
      have hyU : y ∈ cutComponent Δ F z := klein_injective he ▸ hv
      have hyI : y ∈ interior (pieceDomain Δ F z) := by
        rwa [pieceDomain_interior_eq_component Δ F z hz]
      exact disjoint_interior_frontier.le_bot ⟨hyI, hyF⟩
    exact ⟨hyB, (boundaryAxisAffine_zero_iff P y).mp
      ((centerOrientedAffine_zero _ _ _).mp hzero)⟩
  · rintro ⟨hyB, hyL⟩
    have hzero : f (klein y) = 0 := (centerOrientedAffine_zero _ _ _).mpr
      ((boundaryAxisAffine_zero_iff P y).mpr hyL)
    obtain ⟨v, hv, he⟩ := (hg (klein y) hyB).2.mpr hzero.le
    have hyC : y ∈ pieceDomain Δ F z := klein_injective he ▸ hv
    refine ⟨hyB, (mem_frontier_iff_notMem_interior hyC).mpr ?_⟩
    intro hyI
    have hyU : y ∈ cutComponent Δ F z := by
      rwa [pieceDomain_interior_eq_component Δ F z hz] at hyI
    have hlt := (hg (klein y) hyB).1.mp ⟨y, hyU, rfl⟩
    exact (ne_of_lt hlt) hzero

/-- The earlier actual orbit homeomorphism now has the true closed-domain interior as source. -/
def interiorComponentOrbitHomeomorph (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) :
    (OrbitSurface.projection (pieceGroup Δ F z) '' interior (pieceDomain Δ F z)) ≃ₜ
      ambientComponentImage Δ F z := by
  rw [pieceDomain_interior_eq_component Δ F z hz]
  exact componentOrbitHomeomorph Δ F z

/-- All presently established ordinary geometry belongs to the very same original
stabilizer and closure; finite area, boundary periods and finite type are not asserted here. -/
theorem pieceDomain_geometry (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    Invariant (pieceGroup Δ F z) (pieceDomain Δ F z) ∧
      IsClosed (pieceDomain Δ F z) ∧ GeodesicallyConvex (pieceDomain Δ F z) ∧
      (interior (pieceDomain Δ F z)).Nonempty ∧
      LocallyGeodesicBoundary (pieceDomain Δ F z) ∧
      interior (pieceDomain Δ F z) = cutComponent Δ F z :=
  ⟨pieceDomain_invariant Δ F z, pieceDomain_closed Δ F z,
    pieceDomain_geodesicallyConvex Δ F z, pieceDomain_interior_nonempty Δ F z hz,
    pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz,
    pieceDomain_interior_eq_component Δ F z hz⟩

end WP.Geometry.HyperbolicModel.FiniteCut
