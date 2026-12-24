import Papers.WP.Proof.External.ArbitraryQuotientNullJordanDisk
import Papers.WP.Proof.Geometry.ActualFiniteCutKleinConvexity
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskCharge
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.Separation

/-! A Jordan disk with boundary in a convex finite cut lifts injectively
to its actual geometric domain. This applies the available ordinary
null-loop Jordan theorem on the complete quotient of the piece group. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory Metric _root_.Topology
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.V5.Local.ConformalWitness.LoopSeparation
open WP.Topology.SimpleLoopPrimitive

private theorem compact_subset_closed_convex_of_frontier_subset
    (K A : Set ℂ) (hK : IsCompact K) (hA : Convex ℝ A) (hAc : IsClosed A)
    (hAne : A.Nonempty) (hF : frontier K ⊆ A) : K ⊆ A := by
  intro x hx
  by_contra hnot
  obtain ⟨f, c, hA', hx'⟩ := geometric_hahn_banach_closed_point hA hAc hnot
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ f.continuous.continuousOn
  have hFy : y ∈ frontier K := by
    refine ⟨subset_closure hy, ?_⟩
    intro hyI
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hyI)
    let v := x - a
    let t := r / (2 * (‖v‖ + 1))
    have ht : 0 < t := by dsimp [t]; positivity
    have hv : 0 < f v := by
      dsimp [v]
      rw [map_sub]
      linarith [hA' a ha]
    have hdist : dist (y + t • v) y = t * ‖v‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have hb : y + t • v ∈ ball y r := by
      rw [Metric.mem_ball, hdist]
      dsimp only [t]
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))).mpr
      nlinarith [norm_nonneg v]
    have hnew : f (y + t • v) ≤ f y := hmax (interior_subset (hball hb))
    rw [map_add, map_smul, smul_eq_mul] at hnew
    linarith [mul_pos ht hv]
  have hmaxx : f x ≤ f y := hmax hx
  linarith [hA' y (hF hFy)]

/-- Compact regions with boundary in the closed geometric domain of a
finite cut lie entirely in that domain. The convexity is in its actual
Klein chart, including when the domain approaches the ideal boundary. -/
theorem compact_region_subset_klein_convex_domain (K C : Set ℍ)
    (hK : IsCompact K) (hC : IsClosed C) (hconv : Convex ℝ (klein '' C))
    (hCne : C.Nonempty) (hF : frontier K ⊆ C) : K ⊆ C := by
  have hpre : klein ⁻¹' frontier (klein '' K) = frontier K := by
    rw [klein_chart_openEmbedding.isOpenMap.preimage_frontier_eq_frontier_preimage
      continuous_klein, preimage_image_eq _ klein_injective]
  have hKcomp : IsCompact (klein '' K) := hK.image continuous_klein
  have hsub : frontier (klein '' K) ⊆ closure (klein '' C) := by
    intro w hw
    have hw' : w ∈ klein '' K :=
      hKcomp.isClosed.closure_eq.subset (frontier_subset_closure hw)
    obtain ⟨x, hx, rfl⟩ := hw'
    have hxF : x ∈ frontier K := hpre ▸ hw
    exact subset_closure ⟨x, hF hxF, rfl⟩
  have hall := compact_subset_closed_convex_of_frontier_subset (klein '' K) _
    hKcomp hconv.closure isClosed_closure (hCne.image klein).closure hsub
  have heq : klein ⁻¹' closure (klein '' C) = C := by
    rw [klein_chart_openEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_klein, preimage_image_eq _ klein_injective, hC.closure_eq]
  exact fun x hx => heq ▸ (show x ∈ klein ⁻¹' closure (klein '' C) from hall ⟨x, hx, rfl⟩)

private theorem compact_projection_frontier_eq
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (K : Set ℍ) (hK : IsCompact K) (hI : InjOn (OrbitSurface.projection Γ) K) :
    OrbitSurface.projection Γ '' frontier K = frontier (OrbitSurface.projection Γ '' K) := by
  let π := OrbitSurface.projection Γ
  have hcont := OrbitSurface.continuous_projection Γ
  have hopen := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  have hclosed : IsClosed (π '' K) := (hK.image hcont).isClosed
  have hFin : frontier K ⊆ K := frontier_subset_closure.trans hK.isClosed.closure_eq.subset
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxK := hFin hx
    refine ⟨subset_closure ⟨x, hxK, rfl⟩, ?_⟩
    intro hw
    obtain ⟨r, hr, hrIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ x
    have hrI : InjOn π (ball x r) := fun y hy z hz h =>
      congrArg Subtype.val (hrIso.injective (show
        (fun q : ball x r => π q.val) ⟨y, hy⟩ = (fun q : ball x r => π q.val) ⟨z, hz⟩ from h))
    have hc : IsClosed (π '' (K \ ball x r)) :=
      ((hK.of_isClosed_subset (hK.isClosed.sdiff isOpen_ball) sdiff_subset).image hcont).isClosed
    have hnot : π x ∉ π '' (K \ ball x r) := by
      rintro ⟨y, hy, hxy⟩
      exact hy.2 ((hI hy.1 hxK hxy).symm ▸ mem_ball_self hr)
    have hV : π ⁻¹' (interior (π '' K) ∩ (π '' (K \ ball x r))ᶜ) ∩ ball x r ∈ 𝓝 x :=
      ((isOpen_interior.inter hc.isOpen_compl).preimage hcont |>.inter isOpen_ball).mem_nhds
        ⟨⟨hw, hnot⟩, mem_ball_self hr⟩
    apply hx.2
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hV (by
      rintro y ⟨⟨hy, hv⟩, hyB⟩
      obtain ⟨v, hvK, hvy⟩ := interior_subset hy
      have hvB : v ∈ ball x r := by
        by_contra hn
        exact hv ⟨v, ⟨hvK, hn⟩, hvy⟩
      exact hrI hyB hvB hvy.symm ▸ hvK))
  · intro hw
    obtain ⟨x, hxK, rfl⟩ := hclosed.closure_eq.subset (frontier_subset_closure hw)
    refine ⟨x, ⟨subset_closure hxK, ?_⟩, rfl⟩
    intro hx
    exact hw.2 (interior_maximal (image_mono interior_subset)
      (hopen _ isOpen_interior) ⟨x, hx, rfl⟩)

/-- A given embedded disk in the complete quotient has a single compact
injective, regular-closed lift. When its frontier lies in the convex
piece, the lift stays there and the projected frontier is the specified loop. -/
theorem exists_regularClosed_lifted_jordan_disk_in_convex_piece
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hC : IsClosed C) (hCne : C.Nonempty)
    (hconv : Convex ℝ (klein '' C)) (f : ClosedLoop (OrbitSurface Γ))
    (d : DiskBoundedBy f) (hf : f.trace ⊆ imageDomain Γ C) :
    ∃ K : Set ℍ, IsCompact K ∧ K ⊆ C ∧ InjOn (OrbitSurface.projection Γ) K ∧
      OrbitSurface.projection Γ '' K = range d.map ∧
      OrbitSurface.projection Γ '' frontier K = f.trace ∧
      closure (interior K) = K := by
  let π := OrbitSurface.projection Γ
  let t₀ : ClosedDisk := ⟨0, by simp [ClosedDisk]⟩
  let _ : ContractibleSpace ClosedDisk :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨t₀.val, t₀.property⟩
  let _ : LocallyPathConnectedSpace ClosedDisk :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let _ : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨z, hz⟩ := OrbitSurface.projection_surjective Γ (d.map t₀)
  obtain ⟨g, ⟨_hg0, hg⟩, _⟩ :=
    (Loops.projection_isQuotientCoveringMap Γ).isCoveringMap.existsUnique_continuousMap_lifts
      d.map t₀ z hz
  let K := range g
  have hK : IsCompact K := isCompact_range g.continuous
  have hI : InjOn (OrbitSurface.projection Γ) K := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    apply congrArg g
    apply d.embedding.injective
    exact (congrFun hg a).symm.trans (hab.trans (congrFun hg b))
  have hKproj : OrbitSurface.projection Γ '' K = range d.map := by
    change OrbitSurface.projection Γ '' range g = range d.map
    rw [← Set.range_comp, show OrbitSurface.projection Γ ∘ g = d.map from hg]
  have hKfront : OrbitSurface.projection Γ '' frontier K = f.trace := by
    rw [compact_projection_frontier_eq Γ K hK hI, hKproj, d.frontier_eq]
  have hKsub : K ⊆ C := by
    apply compact_region_subset_klein_convex_domain K C hK hC hconv hCne
    intro x hx
    have h := hf (hKfront.subset ⟨x, hx, rfl⟩)
    rw [← preimage_imageDomain Γ C hInv]
    exact h
  let U : Set ClosedDisk := {z | dist z.val (0 : ℂ) < 1}
  have hUproj : (Subtype.val : ClosedDisk → ℂ) '' U = ball 0 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hxD : x ∈ ClosedDisk := ball_subset_closedBall hx
      exact ⟨⟨x, hxD⟩, hx, rfl⟩
  have hDense : closure U = univ := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      hUproj, closure_ball (0 : ℂ) one_ne_zero]
    exact eq_univ_of_forall Subtype.property
  have hIns (u : ClosedDisk) (hu : u ∈ U) : g u ∈ interior K := by
    have huOpen : π (g u) ∈ interior (range d.map) :=
      interior_maximal (image_subset_range _ _) d.inner_open ⟨u, hu, by
        exact (congrFun hg u).symm⟩
    by_contra hnot
    have huF : g u ∈ frontier K := ⟨subset_closure (mem_range_self u), hnot⟩
    have hKfront' := compact_projection_frontier_eq Γ K hK hI
    rw [hKproj] at hKfront'
    have hFr : π (g u) ∈ frontier (range d.map) :=
      hKfront' ▸ mem_image_of_mem π huF
    exact hFr.2 huOpen
  have hRegular : closure (interior K) = K := by
    apply Subset.antisymm (closure_minimal interior_subset hK.isClosed)
    rintro _ ⟨u, rfl⟩
    have hu : u ∈ closure U := hDense.symm ▸ mem_univ u
    exact (closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact hIns v hv))
      (mem_closure_image (g.continuous.continuousAt) hu)
  exact ⟨K, hK, hKsub, hI, hKproj, hKfront, hRegular⟩

/-- Forget the regular-closed assertion if only the original lift and its
boundary are needed. -/
theorem exists_lifted_jordan_disk_in_convex_piece
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hC : IsClosed C) (hCne : C.Nonempty)
    (hconv : Convex ℝ (klein '' C)) (f : ClosedLoop (OrbitSurface Γ))
    (d : DiskBoundedBy f) (hf : f.trace ⊆ imageDomain Γ C) :
    ∃ K : Set ℍ, IsCompact K ∧ K ⊆ C ∧ InjOn (OrbitSurface.projection Γ) K ∧
      OrbitSurface.projection Γ '' K = range d.map ∧
      OrbitSurface.projection Γ '' frontier K = f.trace := by
  obtain ⟨K, hK, hKC, hI, hKproj, hKfront, _⟩ :=
    exists_regularClosed_lifted_jordan_disk_in_convex_piece Γ C hInv hC hCne hconv f d hf
  exact ⟨K, hK, hKC, hI, hKproj, hKfront⟩

/-- The approved ordinary null-Jordan result gives a compact disk lift
for a null simple loop in the actual bordered finite cut. -/
theorem finiteCut_exists_null_loop_regularClosed_disk_lift
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (PrimitiveAxisBridge.Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ FiniteCut.cutOpen Δ F)
    (f : ClosedLoop (OrbitSurface (FiniteCut.pieceGroup Δ F z)))
    (hSimple : f.Simple) (hNull : basedClass f = 1)
    (hf : f.trace ⊆ imageDomain (FiniteCut.pieceGroup Δ F z) (FiniteCut.pieceDomain Δ F z)) :
    ∃ K : Set ℍ, IsCompact K ∧ K ⊆ FiniteCut.pieceDomain Δ F z ∧
      InjOn (OrbitSurface.projection (FiniteCut.pieceGroup Δ F z)) K ∧
      OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) '' frontier K = f.trace ∧
      closure (interior K) = K := by
  let Γ := FiniteCut.pieceGroup Δ F z
  let C := FiniteCut.pieceDomain Δ F z
  obtain ⟨d⟩ := WP.V5.Local.ConformalWitness.OrdinaryNullJordan.null_simple_disk Γ f hSimple hNull
  obtain ⟨K, hk, hs, hi, _hp, hf', hReg⟩ :=
    exists_regularClosed_lifted_jordan_disk_in_convex_piece Γ C
      (FiniteCut.pieceDomain_invariant Δ F z) (FiniteCut.pieceDomain_closed Δ F z)
      ⟨z, subset_closure (FiniteCut.mem_cutComponent Δ F z hz)⟩
      (FiniteCut.pieceDomain_klein_convex Δ F z) f d hf
  exact ⟨K, hk, hs, hi, hf', hReg⟩

theorem finiteCut_exists_null_loop_disk_lift
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (PrimitiveAxisBridge.Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ FiniteCut.cutOpen Δ F)
    (f : ClosedLoop (OrbitSurface (FiniteCut.pieceGroup Δ F z)))
    (hSimple : f.Simple) (hNull : basedClass f = 1)
    (hf : f.trace ⊆ imageDomain (FiniteCut.pieceGroup Δ F z) (FiniteCut.pieceDomain Δ F z)) :
    ∃ K : Set ℍ, IsCompact K ∧ K ⊆ FiniteCut.pieceDomain Δ F z ∧
      InjOn (OrbitSurface.projection (FiniteCut.pieceGroup Δ F z)) K ∧
      OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) '' frontier K = f.trace := by
  obtain ⟨K, hK, hKC, hI, hFront, _⟩ :=
    finiteCut_exists_null_loop_regularClosed_disk_lift Δ F z hz f hSimple hNull hf
  exact ⟨K, hK, hKC, hI, hFront⟩

end WP.Spectral.RelativeGeodesic
