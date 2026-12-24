import Papers.WP.Proof.Local.ConformalWitness.LoopSeparation.NullJordanCandidate
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskNeighborhood
import Papers.WP.Proof.Topology.Annulus.LoopCircleEmbedding
import Papers.WP.Proof.Topology.PlanarJordan
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! The exact ordinary null Jordan disk in the original discrete free orbit
surface. The proof uses the planar Jordan–Schönflies theorem on the original
closed lift and the actual deck action to project the full disk injectively. -/

noncomputable section
set_option autoImplicit false

open Filter Metric Set
open scoped MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.SimpleLoopPrimitive
open WP.Spectral.RelativeGeodesic (isPreconnected_unit_annulus exists_open_projection_injOn_of_compact)

namespace WP.V5.Local.ConformalWitness.OrdinaryNullJordan

local notation "unitDisk" => closedBall (0 : ℂ) 1

private theorem isPreconnected_compl_charted_disk (e : ℂ ≃ₜ ℍ) :
    IsPreconnected ((e '' unitDisk)ᶜ) := by
  have hE : IsPreconnected (unitDiskᶜ) := by
    refine isPreconnected_of_forall_pair (fun x hx y hy => ?_)
    let r := max (dist x 0) (dist y 0) + 1
    have hxR : dist x 0 < r := by
      dsimp [r]
      linarith [le_max_left (dist x 0) (dist y 0)]
    have hyR : dist y 0 < r := by
      dsimp [r]
      linarith [le_max_right (dist x 0) (dist y 0)]
    exact ⟨ball 0 r \ unitDisk, fun _ hz => hz.2, ⟨hxR, hx⟩, ⟨hyR, hy⟩,
      isPreconnected_unit_annulus r⟩
  rw [← e.image_compl]
  exact hE.image _ e.continuous.continuousOn

private theorem charted_disk_frontier_subset_or_subset
    {T : Type*} [TopologicalSpace T]
    {A B : Set T} (hA : IsClosed A) (hB : IsPreconnected B)
    (hDisj : Disjoint B (frontier A)) : B ⊆ interior A ∨ B ⊆ Aᶜ := by
  apply hB.subset_or_subset isOpen_interior hA.isOpen_compl
    (disjoint_left.mpr fun _ hx hy => hy (interior_subset hx))
  intro x hx
  by_cases h : x ∈ A
  · left
    by_contra hInt
    exact disjoint_left.mp hDisj hx ⟨subset_closure h, hInt⟩
  · exact Or.inr h

/-- Two charted Jordan disks in the upper half plane with disjoint
boundaries are disjoint or strictly nested. -/
private theorem charted_jordan_disks_disjoint_or_nested (e f : ℂ ≃ₜ ℍ)
    (hDisj : Disjoint (frontier (e '' unitDisk)) (frontier (f '' unitDisk))) :
    Disjoint (e '' unitDisk) (f '' unitDisk) ∨
      e '' unitDisk ⊆ interior (f '' unitDisk) ∨
      f '' unitDisk ⊆ interior (e '' unitDisk) := by
  let A := e '' unitDisk
  let B := f '' unitDisk
  have hA : IsCompact A := (isCompact_closedBall _ _).image e.continuous
  have hB : IsCompact B := (isCompact_closedBall _ _).image f.continuous
  have hBFront : IsPreconnected (frontier B) := by
    rw [← f.image_frontier, frontier_closedBall _ one_ne_zero]
    exact (isConnected_sphere (by simp) (0 : ℂ) (by norm_num : 0 ≤ (1 : ℝ))).isPreconnected.image
      _ f.continuous.continuousOn
  rcases charted_disk_frontier_subset_or_subset hA.isClosed hBFront hDisj.symm with hInside | hOutside
  · have hExtDisj : Disjoint Aᶜ (frontier B) :=
      disjoint_left.mpr fun _ hAc hx => hAc (interior_subset (hInside hx))
    have hExt := charted_disk_frontier_subset_or_subset hB.isClosed
      (isPreconnected_compl_charted_disk e) hExtDisj
    have hExtB : Aᶜ ⊆ Bᶜ := hExt.resolve_left (by
      intro hAbs
      have hUniv : A ∪ B = univ := eq_univ_of_forall fun x => by
        by_cases hx : x ∈ A
        · exact Or.inl hx
        · exact Or.inr (interior_subset (hAbs hx))
      have hComp : IsCompact (univ : Set ℂ) := by
        have h := ((hA.union hB).image e.symm.continuous)
        rwa [hUniv, image_univ_of_surjective e.symm.surjective] at h
      obtain ⟨r, hr⟩ := hComp.isBounded.subset_closedBall (0 : ℂ)
      let R := max r 0 + 1
      have hR0 : 0 ≤ R := by dsimp [R]; linarith [le_max_right r (0 : ℝ)]
      have hRr : r < R := by dsimp [R]; linarith [le_max_left r (0 : ℝ)]
      have hDist : dist (R : ℂ) 0 = R := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0]
      have hBound := mem_closedBall.mp (hr (mem_univ (R : ℂ)))
      exact hRr.not_ge (by simpa only [hDist] using hBound))
    have hBA : B ⊆ A := fun x hx => by
      by_contra h
      exact (hExtB h) hx
    right
    right
    intro x hx
    by_cases h : x ∈ interior B
    · exact interior_mono hBA h
    · exact hInside ⟨subset_closure hx, h⟩
  · have hAConn : IsPreconnected A :=
      (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ e.continuous.continuousOn
    have hADisj : Disjoint A (frontier B) :=
      disjoint_left.mpr fun _ hAx hBx => (hOutside hBx) hAx
    rcases charted_disk_frontier_subset_or_subset hB.isClosed hAConn hADisj with hAB | hAB
    · exact Or.inr (Or.inl hAB)
    · exact Or.inl (disjoint_left.mpr fun _ hx hy => hAB hx hy)

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem orbit_projection_compact_frontier
    {K : Set ℍ} (hK : IsCompact K) (hInj : InjOn (OrbitSurface.projection Γ) K) :
    OrbitSurface.projection Γ '' frontier K =
      frontier (OrbitSurface.projection Γ '' K) := by
  let π := OrbitSurface.projection Γ
  have hπ := OrbitSurface.continuous_projection Γ
  have hOpen := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  obtain ⟨U, hU, hKU, hInject⟩ := exists_open_projection_injOn_of_compact Γ K hK hInj
  let p := OpenPartialHomeomorph.ofContinuousOpen (hInject.toPartialEquiv π U)
    hπ.continuousOn hOpen hU
  have hImage : p.IsImage K (π '' K) := OpenPartialHomeomorph.IsImage.of_image_eq (by
    change π '' (U ∩ K) = (π '' U) ∩ (π '' K)
    rw [inter_eq_right.mpr hKU, inter_eq_right.mpr (image_mono hKU)])
  have hFront := hImage.frontier.image_eq
  change π '' (U ∩ frontier K) = (π '' U) ∩ frontier (π '' K) at hFront
  have hFrontLeft : frontier K ⊆ U :=
    frontier_subset_closure.trans (hK.isClosed.closure_eq.subset.trans hKU)
  have hFrontRight : frontier (π '' K) ⊆ π '' U :=
    frontier_subset_closure.trans ((hK.image hπ).isClosed.closure_eq.subset.trans (image_mono hKU))
  rwa [inter_eq_right.mpr hFrontLeft, inter_eq_right.mpr hFrontRight] at hFront

omit [IsCancelSMul Γ ℍ] in
/-- Strict containment would trap the entire positive orbit of a boundary
point in a compact set and simultaneously force the powers to be distinct. -/
private theorem deck_not_maps_compact_to_interior
    {K : Set ℍ} (hK : IsCompact K) {x : ℍ} (hx : x ∈ frontier K) (γ : Γ) :
    ¬ (fun z : ℍ => γ • z) '' K ⊆ interior K := by
  intro hMove
  have hxK : x ∈ K := hK.isClosed.closure_eq.subset hx.1
  have hPow (n : ℕ) : γ ^ n • x ∈ K := by
    induction n with
    | zero => simpa only [pow_zero, one_smul] using hxK
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact interior_subset (hMove ⟨γ ^ n • x, ih, rfl⟩)
  have hNotFinite : ¬ IsOfFinOrder γ := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, hEq⟩
    cases n with
    | zero => omega
    | succ n =>
      have h : γ ^ n.succ • x ∈ interior K := by
        rw [pow_succ', mul_smul]
        exact hMove ⟨γ ^ n • x, hPow n, rfl⟩
      rw [hEq, one_smul] at h
      exact hx.2 h
  let E : Set Γ := {δ | ((fun z : ℍ => δ • z) '' {x} ∩ K).Nonempty}
  have hE : E.Finite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
    (Γ := Γ) (K := {x}) (L := K) isCompact_singleton hK
  have hInto : range (fun n : ℕ => γ ^ n) ⊆ E := by
    rintro _ ⟨n, rfl⟩
    exact ⟨γ ^ n • x, ⟨⟨x, mem_singleton _, rfl⟩, hPow n⟩⟩
  exact (infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.mpr hNotFinite)).not_finite
    (hE.subset hInto)

/-- A disk with injective projected boundary has injective projection on
its whole closed carrier. -/
private theorem charted_disk_injOn_projection (e : ℂ ≃ₜ ℍ)
    (hFront : InjOn (OrbitSurface.projection Γ) (frontier (e '' unitDisk))) :
    InjOn (OrbitSurface.projection Γ) (e '' unitDisk) := by
  let K := e '' unitDisk
  let π := OrbitSurface.projection Γ
  have hK : IsCompact K := (isCompact_closedBall _ _).image e.continuous
  have hxFront : e (1 : ℂ) ∈ frontier K := by
    rw [← e.image_frontier, frontier_closedBall _ one_ne_zero]
    exact mem_image_of_mem _ (mem_sphere.mpr (by simp [dist_eq_norm]))
  intro x hx y hy hxy
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ x y).mp hxy
  by_cases hOne : γ = 1
  · simpa only [hOne, one_smul] using hγ
  let T : ℍ ≃ₜ ℍ := Homeomorph.smul γ
  have hChart : (e.trans T) '' unitDisk = T '' K := by
    change (T ∘ e) '' unitDisk = _
    rw [image_comp]
  have hDisj : Disjoint (frontier K) (frontier (T '' K)) := by
    rw [← T.image_frontier]
    refine Set.disjoint_left.mpr ?_
    rintro u hu ⟨v, hv, rfl⟩
    have hEq : T v = v := hFront hu hv (OrbitSurface.projection_smul Γ γ v)
    exact hOne (IsCancelSMul.right_cancel γ (1 : Γ) v
      (by simpa only [T, Homeomorph.smul_apply, one_smul] using hEq))
  have hNested := charted_jordan_disks_disjoint_or_nested e (e.trans T)
    (hChart.symm ▸ hDisj)
  rw [hChart] at hNested
  rcases hNested with hApart | hInto | hOut
  · exact (Set.disjoint_left.mp hApart hy ⟨x, hx, hγ⟩).elim
  · have hInv : T.symm '' K ⊆ interior K := by
      calc
        T.symm '' K ⊆ T.symm '' interior (T '' K) := image_mono hInto
        _ = interior K := by rw [T.symm.image_interior, ← image_comp, T.symm_comp_self, image_id]
    have hInv' : (fun z : ℍ => γ⁻¹ • z) '' K ⊆ interior K := by
      simpa only [T, Homeomorph.smul_symm, Homeomorph.smul_apply] using hInv
    exact (deck_not_maps_compact_to_interior hK hxFront γ⁻¹ hInv').elim
  · exact (deck_not_maps_compact_to_interior hK hxFront γ hOut).elim

private theorem circleMap_range {X : Type*} [TopologicalSpace X] (f : ClosedLoop X) :
    range f.circleMap = f.trace := by
  apply Subset.antisymm
  · rintro x ⟨t, rfl⟩
    induction t using Quot.ind with
    | _ s => exact ⟨s, rfl⟩
  · rintro x ⟨t, rfl⟩
    exact ⟨Quot.mk _ t, rfl⟩

/-- The original simple null loop bounds a compact embedded closed disk
in the same actual orbit surface, with its original boundary parameters. -/
theorem null_simple_disk :
    WP.V5.Local.ConformalWitness.LoopSeparation.NullJordanDiskTarget := by
  intro Γ instDiscrete instFree f hf hNull
  let π := OrbitSurface.projection Γ
  let cov := OrbitSurface.projection_isCoveringMap Γ
  obtain ⟨z, hz⟩ := OrbitSurface.projection_surjective Γ (f.map 0)
  let F := cov.liftPath f.map z hz.symm
  let zFiber : π ⁻¹' ({f.map 0} : Set (OrbitSurface Γ)) := ⟨z, hz⟩
  have hMon : (cov.monodromy (basedClass f) zFiber : ℍ) = F 1 := rfl
  have hLiftClose : F 0 = F 1 := by
    rw [hNull, FundamentalGroup.one_def, cov.monodromy_refl] at hMon
    exact (cov.liftPath_zero f.map z hz.symm).trans hMon
  let g : ClosedLoop ℍ := ⟨F, hLiftClose⟩
  have hF (t : unitInterval) : π (F t) = f.map t :=
    congrFun (cov.liftPath_lifts f.map z hz.symm) t
  have hg : g.Simple := by
    intro s hs t ht he
    apply hf hs ht
    exact (hF s).symm.trans ((congrArg π he).trans (hF t))
  have hSphereProj (a : sphere (0 : ℂ) 1) :
      π (sphereMap g a) = sphereMap f a := by
    change π (g.circleMap (circleDomain.symm a)) = f.circleMap (circleDomain.symm a)
    generalize circleDomain.symm a = t
    induction t using Quot.ind with
    | _ s => exact hF s
  let c : ℍ ≃ₜ ℂ := fermiChart.trans Complex.equivRealProdCLM.toHomeomorph.symm
  let w : C(sphere (0 : ℂ) 1, ℂ) := ⟨c ∘ sphereMap g, c.continuous.comp (sphereMap g).continuous⟩
  obtain ⟨a, ha⟩ := WP.Topology.PlanarJordan.extend_circle w
    (c.injective.comp (sphereMap_injective g hg))
  let e : ℂ ≃ₜ ℍ := a.trans c.symm
  have hParam (u : sphere (0 : ℂ) 1) : π (e u.val) = sphereMap f u := by
    change π (c.symm (a u.val)) = _
    rw [ha u]
    change π (c.symm (c (sphereMap g u))) = _
    rw [c.symm_apply_apply, hSphereProj]
  let K := e '' unitDisk
  have hK : IsCompact K := (isCompact_closedBall _ _).image e.continuous
  have hFrontK : frontier K = e '' sphere (0 : ℂ) 1 := by
    rw [← e.image_frontier, frontier_closedBall _ one_ne_zero]
  have hFrontInj : InjOn π (frontier K) := by
    rw [hFrontK]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ he
    have hEq : (⟨s, hs⟩ : sphere (0 : ℂ) 1) = ⟨t, ht⟩ :=
      sphereMap_injective f hf ((hParam ⟨s, hs⟩).symm.trans (he.trans (hParam ⟨t, ht⟩)))
    exact congrArg (fun u : sphere (0 : ℂ) 1 => e u.val) hEq
  have hInj : InjOn π K := charted_disk_injOn_projection e hFrontInj
  have hBoundary (u : LoopCircle) : π (e (circleDomain u).val) = f.circleMap u := by
    rw [hParam (circleDomain u)]
    change f.circleMap (circleDomain.symm (circleDomain u)) = f.circleMap u
    rw [circleDomain.symm_apply_apply]
  let m : C(ClosedDisk, OrbitSurface Γ) := ⟨fun u => π (e u.val),
    (OrbitSurface.continuous_projection Γ).comp (e.continuous.comp continuous_subtype_val)⟩
  let : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hmInj : Function.Injective m := by
    intro u v huv
    apply Subtype.ext
    apply e.injective
    exact hInj (mem_image_of_mem _ u.property) (mem_image_of_mem _ v.property) huv
  have hEmbedding : Topology.IsEmbedding m := (m.continuous.isClosedEmbedding hmInj).toIsEmbedding
  have hRange : range m = π '' K := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨e u.val, ⟨u.val, u.property, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
  have hOpenImage : m '' {u : ClosedDisk | dist u.val (0 : ℂ) < 1} =
      π '' (e '' ball (0 : ℂ) 1) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨e u.val, ⟨u.val, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨⟨u, ball_subset_closedBall hu⟩, hu, rfl⟩
  have hTrace : π '' frontier K = f.trace := by
    rw [hFrontK, ← circleMap_range]
    ext x
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨circleDomain.symm ⟨u, hu⟩, (hParam ⟨u, hu⟩).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨e (circleDomain t).val, ⟨_, (circleDomain t).property, rfl⟩, hBoundary t⟩
  refine ⟨⟨m, hEmbedding, circleDomain, hBoundary, ?_, ?_⟩⟩
  · rw [hOpenImage]
    exact (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ (e.isOpenMap _ isOpen_ball)
  · rw [hRange, ← orbit_projection_compact_frontier hK hInj, hTrace]


/-- Keep the given lifted Jordan curve and project its full closed disk
injectively when its boundary projects injectively. -/
theorem exists_injective_projected_jordan_carrier (g : ClosedLoop ℍ) (hg : g.Simple)
    (hBoundary : InjOn (OrbitSurface.projection Γ) g.trace) :
    ∃ e : ℂ ≃ₜ ℍ, frontier (e '' unitDisk) = g.trace ∧
      InjOn (OrbitSurface.projection Γ) (e '' unitDisk) := by
  let c : ℍ ≃ₜ ℂ := fermiChart.trans Complex.equivRealProdCLM.toHomeomorph.symm
  let w : C(sphere (0 : ℂ) 1, ℂ) := ⟨c ∘ sphereMap g, c.continuous.comp (sphereMap g).continuous⟩
  obtain ⟨a, ha⟩ := WP.Topology.PlanarJordan.extend_circle w
    (c.injective.comp (sphereMap_injective g hg))
  let e : ℂ ≃ₜ ℍ := a.trans c.symm
  have hParam (u : sphere (0 : ℂ) 1) : e u.val = sphereMap g u := by
    change c.symm (a u.val) = _
    rw [ha u]
    exact c.symm_apply_apply (sphereMap g u)
  have hFront : frontier (e '' unitDisk) = g.trace := by
    rw [← e.image_frontier, frontier_closedBall _ one_ne_zero, ← circleMap_range]
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨circleDomain.symm ⟨u, hu⟩, (hParam ⟨u, hu⟩).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨(circleDomain t).val, (circleDomain t).property, ?_⟩
      rw [hParam (circleDomain t)]
      change g.circleMap (circleDomain.symm (circleDomain t)) = g.circleMap t
      rw [circleDomain.symm_apply_apply]
  exact ⟨e, hFront, charted_disk_injOn_projection e (hFront.symm ▸ hBoundary)⟩

/-- A literal lift of a simple null contour gives an injectively projected
Jordan disk, with frontier equal to the original contour in the orbit surface. -/
theorem exists_projected_jordan_carrier_of_null_simple
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hNull : basedClass f = 1) :
    ∃ (g : ClosedLoop ℍ) (e : ℂ ≃ₜ ℍ),
      (∀ t, OrbitSurface.projection Γ (g.map t) = f.map t) ∧
      frontier (e '' unitDisk) = g.trace ∧
      InjOn (OrbitSurface.projection Γ) (e '' unitDisk) ∧
      frontier (OrbitSurface.projection Γ '' (e '' unitDisk)) = f.trace := by
  let π := OrbitSurface.projection Γ
  let cov := OrbitSurface.projection_isCoveringMap Γ
  obtain ⟨z, hz⟩ := OrbitSurface.projection_surjective Γ (f.map 0)
  let F := cov.liftPath f.map z hz.symm
  let zFiber : π ⁻¹' ({f.map 0} : Set (OrbitSurface Γ)) := ⟨z, hz⟩
  have hMon : (cov.monodromy (basedClass f) zFiber : ℍ) = F 1 := rfl
  have hClose : F 0 = F 1 := by
    rw [hNull, FundamentalGroup.one_def, cov.monodromy_refl] at hMon
    exact (cov.liftPath_zero f.map z hz.symm).trans hMon
  let g : ClosedLoop ℍ := ⟨F, hClose⟩
  have hF (t : unitInterval) : π (g.map t) = f.map t :=
    congrFun (cov.liftPath_lifts f.map z hz.symm) t
  have hg : g.Simple := by
    intro s hs t ht he
    exact hf hs ht ((hF s).symm.trans ((congrArg π he).trans (hF t)))
  have hBoundary : InjOn π g.trace := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ he
    have he' : f.map s = f.map t := (hF s).symm.trans (he.trans (hF t))
    have hST := hf (normalizeEndpoint_mem s) (normalizeEndpoint_mem t)
      ((map_normalizeEndpoint f s).trans (he'.trans (map_normalizeEndpoint f t).symm))
    exact (map_normalizeEndpoint g s).symm.trans
      ((congrArg g.map hST).trans (map_normalizeEndpoint g t))
  obtain ⟨e, he, hInj⟩ := exists_injective_projected_jordan_carrier g hg hBoundary
  have hK : IsCompact (e '' unitDisk) := (isCompact_closedBall _ _).image e.continuous
  refine ⟨g, e, hF, he, hInj, ?_⟩
  rw [← orbit_projection_compact_frontier hK hInj, he]
  ext x
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, (hF t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨g.map t, ⟨t, rfl⟩, hF t⟩

/-- Disjoint projected Jordan boundaries give disjoint or nested actual
carriers. If their images meet, align the original sheets by a deck map. -/
theorem projected_jordan_carriers_disjoint_or_nested (e f : ℂ ≃ₜ ℍ)
    (hInjE : InjOn (OrbitSurface.projection Γ) (e '' unitDisk))
    (hInjF : InjOn (OrbitSurface.projection Γ) (f '' unitDisk))
    (hDisj : Disjoint (frontier (OrbitSurface.projection Γ '' (e '' unitDisk)))
      (frontier (OrbitSurface.projection Γ '' (f '' unitDisk)))) :
    Disjoint (OrbitSurface.projection Γ '' (e '' unitDisk))
        (OrbitSurface.projection Γ '' (f '' unitDisk)) ∨
      OrbitSurface.projection Γ '' (e '' unitDisk) ⊆
        interior (OrbitSurface.projection Γ '' (f '' unitDisk)) ∨
      OrbitSurface.projection Γ '' (f '' unitDisk) ⊆
        interior (OrbitSurface.projection Γ '' (e '' unitDisk)) := by
  let π := OrbitSurface.projection Γ
  have hE : IsCompact (e '' unitDisk) := (isCompact_closedBall _ _).image e.continuous
  have hF : IsCompact (f '' unitDisk) := (isCompact_closedBall _ _).image f.continuous
  rw [← orbit_projection_compact_frontier hE hInjE,
    ← orbit_projection_compact_frontier hF hInjF] at hDisj
  by_cases hDisjImages : Disjoint (π '' (e '' unitDisk)) (π '' (f '' unitDisk))
  · exact Or.inl hDisjImages
  obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, hxy⟩ := not_disjoint_iff.mp hDisjImages
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ y x).mp hxy
  let T : ℍ ≃ₜ ℍ := Homeomorph.smul γ
  let f' := f.trans T
  have hf' (A : Set ℂ) : f' '' A = T '' (f '' A) := (image_image T f A).symm
  have hImage (A : Set ℍ) : π '' (T '' A) = π '' A := by
    rw [image_image]
    congr 1
    funext p
    exact OrbitSurface.projection_smul Γ γ p
  have hFront : π '' frontier (f' '' unitDisk) = π '' frontier (f '' unitDisk) := by
    rw [hf', ← T.image_frontier, hImage]
  have hSet : π '' (f' '' unitDisk) = π '' (f '' unitDisk) := by rw [hf', hImage]
  have hDisj' : Disjoint (frontier (e '' unitDisk)) (frontier (f' '' unitDisk)) :=
    disjoint_left.mpr fun p hp hq => disjoint_left.mp hDisj (mem_image_of_mem π hp)
      (hFront ▸ mem_image_of_mem π hq)
  have hx' : x ∈ f' '' unitDisk := by
    rw [hf']
    exact ⟨y, hy, hγ⟩
  have hOpen := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  have hInterior (K : Set ℍ) : π '' interior K ⊆ interior (π '' K) :=
    interior_maximal (image_mono interior_subset) (hOpen _ isOpen_interior)
  rcases charted_jordan_disks_disjoint_or_nested e f' hDisj' with h | h | h
  · exact False.elim (disjoint_left.mp h hx hx')
  · exact Or.inr (Or.inl (hSet ▸ (image_mono h).trans (hInterior _)))
  · exact Or.inr (Or.inr (hSet ▸ (image_mono h).trans (hInterior _)))

end WP.V5.Local.ConformalWitness.OrdinaryNullJordan
