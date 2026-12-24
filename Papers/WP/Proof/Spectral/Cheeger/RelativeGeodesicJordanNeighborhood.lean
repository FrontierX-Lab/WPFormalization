import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskNeighborhood
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskLift
import Papers.WP.Proof.Topology.PlanarJordan
import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiCoordinates

/-! The actual compact region bounded by a planar Jordan curve is the
image of the closed unit disk under its ambient Schönflies chart. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel ConvexDomain WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicGaussBonnet
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry

private theorem isPreconnected_compl_unit_disk :
    IsPreconnected ((closedBall (0 : ℂ) 1)ᶜ) := by
  refine isPreconnected_of_forall_pair (fun x hx y hy => ?_)
  let r := max (dist x 0) (dist y 0) + 1
  have hxR : dist x 0 < r := by
    dsimp [r]
    linarith [le_max_left (dist x 0) (dist y 0)]
  have hyR : dist y 0 < r := by
    dsimp [r]
    linarith [le_max_right (dist x 0) (dist y 0)]
  exact ⟨ball 0 r \ closedBall 0 1, fun _ hz => hz.2,
    ⟨hxR, hx⟩, ⟨hyR, hy⟩, isPreconnected_unit_annulus r⟩

private theorem compact_eq_unit_disk_of_frontier {P : Set ℂ}
    (hP : IsCompact P) (hint : (interior P).Nonempty) (hF : frontier P = sphere 0 1) :
    P = closedBall 0 1 := by
  have hOpen := hP.isClosed.isOpen_compl
  have hDisj : Disjoint (interior P) Pᶜ :=
    Set.disjoint_left.mpr (fun _ hx hnx => hnx (interior_subset hx))
  have hOff {S : Set ℂ} (hS : Disjoint S (sphere (0 : ℂ) 1)) :
      S ⊆ interior P ∪ Pᶜ := by
    intro x hx
    by_cases hxP : x ∈ P
    · left
      by_contra hxi
      exact Set.disjoint_left.mp hS hx (hF ▸
        (show x ∈ frontier P from ⟨subset_closure hxP, hxi⟩))
    · exact Or.inr hxP
  have hExt : ((closedBall (0 : ℂ) 1)ᶜ) ⊆ Pᶜ := by
    have hSphereOutside : Disjoint ((closedBall (0 : ℂ) 1)ᶜ) (sphere (0 : ℂ) 1) :=
      Set.disjoint_left.mpr (fun _ hx hxs => hx (sphere_subset_closedBall hxs))
    apply (isPreconnected_compl_unit_disk.subset_or_subset isOpen_interior hOpen hDisj
      (hOff hSphereOutside)).resolve_left
    intro hInside
    obtain ⟨r, hr⟩ := hP.isBounded.subset_closedBall (0 : ℂ)
    let R := max r 1 + 1
    have hR₁ : 1 < R := by dsimp [R]; linarith [le_max_right r 1]
    have hRr : r < R := by dsimp [R]; linarith [le_max_left r 1]
    have hNorm : dist (R : ℂ) 0 = R := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hRC : (R : ℂ) ∈ (closedBall (0 : ℂ) 1)ᶜ := fun h =>
      hR₁.not_ge (by simpa only [hNorm] using mem_closedBall.mp h)
    have hRb := mem_closedBall.mp (hr (interior_subset (hInside hRC)))
    exact hRr.not_ge (by simpa only [hNorm] using hRb)
  have hPB : P ⊆ closedBall 0 1 :=
    fun x hx => by
      by_contra h
      exact hExt h hx
  have hBall : ball (0 : ℂ) 1 ⊆ interior P := by
    apply ((convex_ball (0 : ℂ) 1).isPreconnected.subset_or_subset isOpen_interior hOpen hDisj
      (hOff (Set.disjoint_left.mpr (fun _ hx hxs =>
        (mem_ball.mp hx).ne (mem_sphere.mp hxs))))).resolve_right
    intro hEmpty
    obtain ⟨x, hx⟩ := hint
    have hxP := interior_subset hx
    have hxLt : dist x 0 < 1 := lt_of_le_of_ne (mem_closedBall.mp (hPB hxP)) (fun he =>
      (show x ∈ frontier P from hF.symm ▸ (mem_sphere.mpr he)).2 hx)
    exact hEmpty (mem_ball.mpr hxLt) hxP
  apply subset_antisymm hPB
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact closure_minimal (hBall.trans interior_subset) hP.isClosed

/-- A compact hyperbolic-plane region with nonempty interior whose frontier
is a simple parametrized circle admits an ambient Jordan disk chart. -/
theorem exists_ambient_chart_of_compact_jordan_region
    (K : Set ℍ) (hK : IsCompact K) (hInt : (interior K).Nonempty)
    (f : C(sphere (0 : ℂ) 1, ℍ)) (hf : Function.Injective f)
    (hF : frontier K = range f) :
    ∃ e : ℂ ≃ₜ ℍ, e '' closedBall (0 : ℂ) 1 = K := by
  let c : ℍ ≃ₜ ℂ := fermiChart.trans Complex.equivRealProdCLM.toHomeomorph.symm
  let g : C(sphere (0 : ℂ) 1, ℂ) := ⟨c ∘ f, c.continuous.comp f.continuous⟩
  obtain ⟨a, ha⟩ := WP.Topology.PlanarJordan.extend_circle g (c.injective.comp hf)
  let e : ℂ ≃ₜ ℍ := a.trans c.symm
  have he : ∀ z : sphere (0 : ℂ) 1, e z.val = f z := by
    intro z
    change c.symm (a z.val) = _
    rw [ha z]
    exact c.symm_apply_apply _
  have hSphere : e '' sphere (0 : ℂ) 1 = range f := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (he ⟨z, hz⟩).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, z.property, he z⟩
  let P := e.symm '' K
  have hP : IsCompact P := hK.image e.symm.continuous
  have hPInt : (interior P).Nonempty := by
    rw [show interior P = e.symm '' interior K from (e.symm.image_interior K).symm]
    exact hInt.image e.symm
  have hPF : frontier P = sphere (0 : ℂ) 1 := by
    rw [show frontier P = e.symm '' frontier K from (e.symm.image_frontier K).symm,
      hF, ← hSphere, ← image_comp]
    simp
  refine ⟨e, ?_⟩
  rw [← compact_eq_unit_disk_of_frontier hP hPInt hPF]
  dsimp [P]
  rw [← image_comp]
  simp

/-- The injective compact lift of an actual quotient Jordan disk can be
chosen with a global ambient chart. -/
theorem exists_charted_lifted_jordan_disk_in_convex_piece
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hC : IsClosed C) (hCne : C.Nonempty)
    (hconv : Convex ℝ (klein '' C)) (f : ClosedLoop (OrbitSurface Γ))
    (d : DiskBoundedBy f) (hf : f.trace ⊆ imageDomain Γ C) :
    ∃ e : ℂ ≃ₜ ℍ, let K := e '' closedBall (0 : ℂ) 1
      K ⊆ C ∧ InjOn (OrbitSurface.projection Γ) K ∧
      OrbitSurface.projection Γ '' K = range d.map ∧
      OrbitSurface.projection Γ '' frontier K = f.trace := by
  let π := OrbitSurface.projection Γ
  obtain ⟨K, hK, hKC, hI, hProj, hFr⟩ :=
    exists_lifted_jordan_disk_in_convex_piece Γ C hInv hC hCne hconv f d hf
  let pr : K → OrbitSurface Γ := π ∘ Subtype.val
  have hpr : Continuous pr := (OrbitSurface.continuous_projection Γ).comp continuous_subtype_val
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hprinj : Function.Injective pr := fun x y h => Subtype.ext (hI x.property y.property h)
  let b : K ≃ₜ range pr := (hpr.isClosedEmbedding hprinj).isEmbedding.toHomeomorph
  have hRange : range pr = π '' K := by
    ext y
    exact ⟨by rintro ⟨x, rfl⟩; exact ⟨x.val, x.property, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
  have hδ (z : ClosedDisk) : d.map z ∈ range pr := by
    rw [hRange, hProj]
    exact mem_range_self z
  let δ : C(ClosedDisk, range pr) :=
    ⟨fun z => ⟨d.map z, hδ z⟩, d.map.continuous.subtype_mk hδ⟩
  let g : C(ClosedDisk, ℍ) := ⟨Subtype.val ∘ b.symm ∘ δ,
    continuous_subtype_val.comp (b.symm.continuous.comp δ.continuous)⟩
  have hgK (z : ClosedDisk) : g z ∈ K := (b.symm (δ z)).property
  have hgπ (z : ClosedDisk) : π (g z) = d.map z :=
    congrArg Subtype.val (b.apply_symm_apply (δ z))
  let inc : C(sphere (0 : ℂ) 1, ClosedDisk) :=
    ⟨fun z => ⟨z.val, z.property.le⟩, continuous_subtype_val.subtype_mk _⟩
  let q := g.comp inc
  have hqI : Function.Injective q := by
    intro z w he
    have h := congrArg π he
    change π (g (inc z)) = π (g (inc w)) at h
    rw [hgπ, hgπ] at h
    exact Subtype.ext (congrArg (fun u : ClosedDisk => u.val) (d.embedding.injective h))
  have hTrace : range (d.map.comp inc) = f.trace := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      change d.map (inc w) ∈ f.trace
      let a := d.circle.symm w
      have hw := d.circle.apply_symm_apply w
      have hinc : inc (d.circle a) = inc w := congrArg inc hw
      rw [← hinc]
      have hb : d.map (inc (d.circle a)) = f.circleMap a := d.boundary a
      rw [hb]
      obtain ⟨t, ht⟩ := Quot.exists_rep a
      rw [← ht]
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      let a : LoopCircle := Quot.mk loopCircleEndpoint t
      refine ⟨d.circle a, ?_⟩
      change d.map (inc (d.circle a)) = f.map t
      exact d.boundary a
  have hFrontSub : frontier K ⊆ K := frontier_subset_closure.trans hK.isClosed.closure_eq.subset
  have hFront : frontier K = range q := by
    apply subset_antisymm
    · intro x hx
      have hxTr := hFr.subset ⟨x, hx, rfl⟩
      obtain ⟨w, hw⟩ := hTrace.symm.subset hxTr
      refine ⟨w, hI (hgK _) (hFrontSub hx) ?_⟩
      exact (hgπ _).trans hw
    · rintro x ⟨w, rfl⟩
      have hTr : π (q w) ∈ f.trace := by
        change π (g (inc w)) ∈ f.trace
        rw [hgπ]
        exact hTrace.subset (mem_range_self w)
      obtain ⟨y, hy, he⟩ := hFr.symm.subset hTr
      exact hI (hFrontSub hy) (hgK _) he ▸ hy
  have hInt : (interior K).Nonempty := by
    let z : ClosedDisk := ⟨0, by simp [ClosedDisk]⟩
    refine ⟨g z, ?_⟩
    by_contra hn
    have hgz : g z ∈ frontier K := ⟨subset_closure (hgK z), hn⟩
    have hTr := hFr.subset ⟨g z, hgz, rfl⟩
    change π (g z) ∈ f.trace at hTr
    rw [hgπ, ← d.frontier_eq] at hTr
    have hzO : d.map z ∈ interior (range d.map) :=
      interior_maximal (image_subset_range _ _) d.inner_open ⟨z, by simp [z], rfl⟩
    exact hTr.2 hzO
  obtain ⟨e, he⟩ := exists_ambient_chart_of_compact_jordan_region K hK hInt q hqI hFront
  refine ⟨e, ?_⟩
  dsimp only
  rw [he]
  exact ⟨hKC, hI, hProj, hFr⟩

end WP.Spectral.RelativeGeodesic
