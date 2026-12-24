import Papers.WP.Proof.Geometry.ActualMixedMateNormalization

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric unitInterval _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] (C : Set ℍ) (o : ℍ)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hc : klein o ∈ interior (affineRegion f)) (hcompact : IsCompact (affineRegion f))
variable (hInv : Invariant Γ C)
variable (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
variable (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (A : Set ℍ) (hAD : A ⊆ fundamentalDomain Γ C o)
variable (hsat : ∀ x ∈ fundamentalDomain Γ C o, ∀ y ∈ fundamentalDomain Γ C o,
  OrbitSurface.projection Γ x = OrbitSurface.projection Γ y → x ∈ A → y ∈ A)
variable (P : MixedIdealIndex f (klein o) hc → SL(2, ℝ))
variable (q : MixedIdealIndex f (klein o) hc → ℝ) (δ : ℝ)
variable (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ)
variable (hordered : ∀ i : Fin (affineVertices f).card,
  ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧
    mixedRetainedSideStart f (klein o) hc P q δ hq hδ i =
      AffineMap.lineMap (orderedAffineVertex f (klein o) hc i)
        (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card i)) s ∧
    mixedRetainedSideFinish f (klein o) hc P q δ hq hδ i =
      AffineMap.lineMap (orderedAffineVertex f (klein o) hc i)
        (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card i)) t)
variable (hemb : ∀ i, IsClosedEmbedding (mixedRetainedSideArc f (klein o) hc P q δ hq hδ hsub i))
variable (hrange : ∀ i, range (mixedRetainedSideArc f (klein o) hc P q δ hq hδ hsub i) =
  mixedRetainedSide f (klein o) hc A i)

include hcompact hInv hclosure hpoint hsub hAD hsat hordered hemb hrange in
/-- On the actual retained arcs, the already constructed mate parameter really is
strictly order-reversing and exchanges both exact endpoints. -/
theorem mixed_retained_mate_normalized (s : trueCyclicSeamLabels Γ o f hc) :
    ∃ j : Fin (affineVertices f).card,
      closedRelativeDeckContact Γ o f s.val.2⁻¹ = segment ℝ
        (orderedAffineVertex f (klein o) hc j)
        (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card j)) ∧
      ∃ Ψ : I ≃ₜ I, StrictAnti Ψ ∧ Ψ 0 = 1 ∧ Ψ 1 = 0 ∧
        ∀ t : I, s.val.2⁻¹ • mixedRetainedSideArc f (klein o) hc P q δ hq hδ hsub s.val.1 t =
          mixedRetainedSideArc f (klein o) hc P q δ hq hδ hsub j (Ψ t) := by
  obtain ⟨j, hj, Ψ, he⟩ := exists_retained_side_mate_reparam Γ o f hc C A hInv hclosure
    hpoint hsub hcompact hAD hsat
    (mixedRetainedSideArc f (klein o) hc P q δ hq hδ hsub) hemb hrange s
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((s.val.2⁻¹ : Γ) : SL(2, ℝ))
  obtain ⟨x, hx⟩ : (mixedRetainedSide f (klein o) hc A s.val.1).Nonempty := by
    rw [← hrange]; exact ⟨_, 0, rfl⟩
  have hxD := hAD hx.2
  have hxC : x ∈ restrictedContact Γ C o s.val.2 := by
    refine ⟨hxD.2, hxD.1, ?_⟩
    exact (dist_eq_iff_kleinDistanceForm_zero o (s.val.2 • o) x).mpr
      ((s.property.2.symm ▸ hx.1).2)
  have him := kleinAction_image_closedRelativeDeckContact Γ C o f hInv hpoint hsub
    s.val.2 ⟨x, hxC⟩
  have himage : kleinAction g '' segment ℝ
      (orderedAffineVertex f (klein o) hc s.val.1)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card s.val.1)) =
      segment ℝ (orderedAffineVertex f (klein o) hc j)
        (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card j)) := by
    rw [← s.property.2, him, hj]
  have hswap := relative_seam_endpoints_reverse Γ o f hcompact hc hsub s.val.1 j
    s.val.2 s.property.1 (s.property.2.symm ▸ left_mem_segment ℝ _ _).2
      (s.property.2.symm ▸ right_mem_segment ℝ _ _).2 himage
  obtain ⟨si, ti, hsi, hiti, hti, hsiE, htiE⟩ := hordered s.val.1
  obtain ⟨sj, tj, _hsj, hjtj, _htj, hsjE, htjE⟩ := hordered j
  have hn (k) : ‖orderedAffineVertex f (klein o) hc k‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using
      hsub (orderedAffineVertex_extreme f (klein o) hc k).1
  have ht (u : I) : kleinAction g (AffineMap.lineMap
      (orderedAffineVertex f (klein o) hc s.val.1)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card s.val.1))
      (si + (ti - si) * (u : ℝ))) = AffineMap.lineMap
        (orderedAffineVertex f (klein o) hc j)
        (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card j))
        (sj + (tj - sj) * (Ψ u : ℝ)) := by
    have hh := congrArg klein (he u)
    have hg : kleinAction g (klein (mixedRetainedSideArc f (klein o) hc P q δ hq hδ hsub
        s.val.1 u)) = klein (s.val.2⁻¹ •
          mixedRetainedSideArc f (klein o) hc P q δ hq hδ hsub s.val.1 u) :=
      kleinAction_klein g _
    rw [← hg] at hh
    simpa only [klein_mixedRetainedSideArc, hsiE, htiE, hsjE, htjE, lineMap_trimmed] using hh
  have hanti := trimmed_matrix_transport_strictAnti g _ _ _ _
    (orderedAffineVertex_adjacent_ne f hcompact (klein o) hc j)
    (hn s.val.1) (hn (finRotate (affineVertices f).card s.val.1)) hswap.1 hswap.2
    si ti sj tj hsi hiti hti hjtj Ψ ht
  exact ⟨j, hj, Ψ, hanti.1, hanti.2.1, hanti.2.2, he⟩

omit [IsCancelSMul Γ ℍ] in
include hordered in
/-- Every open retained parameter lies on the genuine original open chord. -/
theorem mixed_retained_open_original (i : Fin (affineVertices f).card) (t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    klein (mixedRetainedSideArc f (klein o) hc P q δ hq hδ hsub i t) ∈ openSegment ℝ
      (orderedAffineVertex f (klein o) hc i)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card i)) := by
  obtain ⟨s, u, hs0, hsu, hu1, hs, hu⟩ := hordered i
  rw [klein_mixedRetainedSideArc, hs, hu, lineMap_trimmed]
  apply lineMap_mem_openSegment
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hsu) ht0]
  · nlinarith [mul_pos (sub_pos.mpr hsu) (sub_pos.mpr ht1)]

/-- Horocycle interiors are free against ALL original closed-domain points, because
they lie in the original domain interior, not because they lie in the cut interior. -/
theorem original_interior_projection_singleton (x y : ℍ)
    (hx : x ∈ interior (fundamentalDomain Γ C o)) (hy : y ∈ fundamentalDomain Γ C o)
    (he : OrbitSurface.projection Γ x = OrbitSurface.projection Γ y) : x = y :=
  interior_dirichlet_projection_fiber Γ o x y (interior_mono inter_subset_left hx) hy.1 he

variable [DiscreteTopology Γ]

omit [Finite ι] in
include hInv hclosure in
/-- A physical open true chord point has no nontrivial original orbit representative. -/
theorem physical_open_projection_singleton (hconv : GeodesicallyConvex C)
    (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (a b : ℂ) (ha : a ∈ affineRegion f) (hb : b ∈ affineRegion f) (hab : a ≠ b)
    (x y : ℍ) (hx : x ∈ fundamentalDomain Γ C o) (hy : y ∈ fundamentalDomain Γ C o)
    (hxopen : klein x ∈ openSegment ℝ a b) (hxphys : x ∈ frontier C)
    (he : OrbitSurface.projection Γ x = OrbitSurface.projection Γ y) : x = y := by
  have hnot (γ : Γ) (hγ : γ ≠ 1) : dist x o ≠ dist x (γ • o) :=
    physical_no_tie_on_true_closed_chord Γ C o hInv hconv ho hgeo f hclosure
      a b ha hb hab x hxopen hxphys γ hγ
  have hh : y ∈ relativePointFiber Γ C o x := ⟨hy, he.symm⟩
  rw [relativePointFiber_eq_singleton_of_no_nonunit_tie Γ C o hInv ⟨x, hx⟩ hnot] at hh
  exact hh.symm

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Geometry.HyperbolicModel.FiniteCut

/-- The finite zero-cell values are actual original characteristic endpoint values. -/
def mixedZeroValues {α K : Type*} [TopologicalSpace K] (A : Set ℍ)
    (arc : α → I → ℍ) (hArcA : ∀ a t, arc a t ∈ A) (q : C(A, K)) : Set K :=
  range (fun a => q ⟨arc a 0, hArcA a 0⟩)

theorem finite_mixedZeroValues {α K : Type*} [Finite α] [TopologicalSpace K]
    (A : Set ℍ) (arc : α → I → ℍ) (hArcA : ∀ a t, arc a t ∈ A) (q : C(A, K)) :
    (mixedZeroValues A arc hArcA q).Finite := Set.finite_range _

theorem mixed_finish_mem_zero {α K : Type*} [TopologicalSpace K]
    (A : Set ℍ) (arc : α → I → ℍ) (hArcA : ∀ a t, arc a t ∈ A) (q : C(A, K))
    (next : α → α) (hjoin : ∀ a, arc a 1 = arc (next a) 0) (a : α) :
    q ⟨arc a 1, hArcA a 1⟩ ∈ mixedZeroValues A arc hArcA q := by
  refine ⟨next a, ?_⟩
  apply congrArg q
  exact Subtype.ext (hjoin a).symm

end WP.Geometry.HyperbolicModel.FiniteCut
