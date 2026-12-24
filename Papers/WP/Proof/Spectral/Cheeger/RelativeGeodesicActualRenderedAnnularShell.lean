import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicProtectedCyclicCarrier
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicMeridianCyclicSupport

/-! The exact compact shell of the original rendered physical annulus
embeds in its original finite-cut interior and an open cyclic sheet. -/

noncomputable section
set_option autoImplicit false
open Function Metric Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.ActualEssentialAnnulus WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

private def toPlane : C(PuncturedPlane, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- The actual punctured-plane shell bounded by two literal aligned
original curves has an open embedding in their same finite cut. -/
theorem exists_actual_open_cyclic_sheet_of_nested_rendered_disks
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (hDis : Disjoint f.trace g.trace) (hfIn : f.trace ⊆ interior (imageDomain Γ C))
    (hgIn : g.trace ⊆ interior (imageDomain Γ C))
    (L R : C(unitInterval,ℍ)) (γ : Γ) (hγ : γ ≠ 1)
    (hPrimitive : ∀ δ : Γ, ∀ n : ℕ, 2 ≤ n → δ ^ n ≠ γ)
    (hL : π ∘ L = f.map) (hR : π ∘ R = g.map)
    (hLend : L 1 = (γ : SL(2, ℝ)) • L 0) (hRend : R 1 = (γ : SL(2, ℝ)) • R 0) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let fK := cyclicLoop Γ γ L hLend
    let gK := cyclicLoop Γ γ R hRend
    ∀ (render : OrbitSurface K ≃ₜ PuncturedPlane)
      (D : DiskBoundedBy (mapLoop toPlane (mapLoop (homeomorphMap render) fK)))
      (E : DiskBoundedBy (mapLoop toPlane (mapLoop (homeomorphMap render) gK))),
      closure (interior (range D.map)) = range D.map → 0 ∈ interior (range D.map) →
      range D.map ⊆ interior (range E.map) →
      let A := (fun x => (render x).val) ⁻¹' (range E.map \ interior (range D.map))
      IsCompact A ∧ frontier A = fK.trace ∪ gK.trace ∧ InjOn p A ∧
      ∃ V : Set (OrbitSurface K), IsOpen V ∧ A ⊆ V ∧ InjOn p V ∧
        p '' V ⊆ interior (imageDomain Γ C) := by
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
  let fK := cyclicLoop Γ γ L hLend
  let gK := cyclicLoop Γ γ R hRend
  change ∀ (render : OrbitSurface K ≃ₜ PuncturedPlane)
    (D : DiskBoundedBy (mapLoop toPlane (mapLoop (homeomorphMap render) fK)))
    (E : DiskBoundedBy (mapLoop toPlane (mapLoop (homeomorphMap render) gK))), _
  intro render D E hReg hO hNest
  let A := (fun x => (render x).val) ⁻¹' (range E.map \ interior (range D.map))
  obtain ⟨S,hRange,hFront⟩ := exists_original_annulus_with_exact_punctured_shell render fK gK D E hReg hO hNest
  have hEq : range S.map = A := hRange
  have hCompact : IsCompact A := hEq ▸ isCompact_range S.map.continuous
  have hFrontA : frontier A = fK.trace ∪ gK.trace := hEq ▸ hFront
  have hInj : InjOn p A := hEq ▸ (cyclic_annulus_projection_injOn Γ γ hγ hPrimitive f g hf hg hDis
    L R hL hR hLend hRend S hFront)
  have hBoundary := cyclic_projection_frontier_subset Γ γ A hCompact
  change frontier (p '' A) ⊆ p '' frontier A at hBoundary
  rw [hFrontA,image_union,cyclicLoop_trace_project Γ γ f L hL hLend,
    cyclicLoop_trace_project Γ γ g R hR hRend] at hBoundary
  have hIn : p '' A ⊆ interior (imageDomain Γ C) := compact_carrier_subset_cut_interior Δ F z hz _
    (hCompact.image p.continuous) (hBoundary.trans (union_subset hfIn hgIn))
  obtain ⟨V,hV,hAV,hVin,hIV,_⟩ := exists_open_original_cyclic_carrier_sheet Γ γ A hCompact
    (interior (imageDomain Γ C)) isOpen_interior hInj hIn
  exact ⟨hCompact,hFrontA,hInj,V,hV,hAV,hIV,hVin⟩

private theorem preconnected_subset_interior_or_compl_of_frontier {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsPreconnected A) (hB : IsClosed B) (hFront : Disjoint A (frontier B)) :
    A ⊆ interior B ∨ A ⊆ Bᶜ := by
  have hCover : A ⊆ interior B ∪ Bᶜ := by
    intro x hx
    by_cases h : x ∈ B
    · left
      by_contra hn
      exact disjoint_left.mp hFront hx ⟨subset_closure h,hn⟩
    · exact Or.inr h
  exact hA.subset_or_subset isOpen_interior hB.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hCover

private theorem original_round_jordan_disk_range {f : ClosedLoop ℂ} (D : DiskBoundedBy f)
    {r : ℝ} (hr : 0 < r) (hTrace : f.trace = sphere (0 : ℂ) r)
    (hOrigin : 0 ∈ interior (range D.map)) : range D.map = closedBall 0 r := by
  let B := range D.map
  let : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hB : IsCompact B := isCompact_range D.map.continuous
  have hFront : frontier B = sphere (0 : ℂ) r := D.frontier_eq.trans hTrace
  have hInside : ball (0 : ℂ) r ⊆ interior B := by
    have hOff : Disjoint (ball (0 : ℂ) r) (frontier B) := by
      rw [hFront]
      exact disjoint_left.mpr (fun _ hx hy => (mem_ball.mp hx).ne (mem_sphere.mp hy))
    apply (preconnected_subset_interior_or_compl_of_frontier (convex_ball _ _).isPreconnected hB.isClosed hOff).resolve_right
    intro hn
    exact hn (mem_ball_self hr) (interior_subset hOrigin)
  have hOutsideConn : IsPreconnected ((closedBall (0 : ℂ) r)ᶜ) := by
    apply isPreconnected_of_forall_pair
    intro x hx y hy
    let R := max (dist x 0) (dist y 0)+1
    have hxR : dist x 0 < R := (le_max_left _ _).trans_lt (by dsimp [R]; linarith)
    have hyR : dist y 0 < R := (le_max_right _ _).trans_lt (by dsimp [R]; linarith)
    exact ⟨ball 0 R \ closedBall 0 r,fun _ h => h.2,⟨hxR,hx⟩,⟨hyR,hy⟩,isPreconnected_planar_annulus hr.le R⟩
  have hOutside : (closedBall (0 : ℂ) r)ᶜ ⊆ Bᶜ := by
    have hOff : Disjoint ((closedBall (0 : ℂ) r)ᶜ) (frontier B) := by
      rw [hFront]
      exact disjoint_left.mpr (fun _ hx hy => hx (sphere_subset_closedBall hy))
    apply (preconnected_subset_interior_or_compl_of_frontier hOutsideConn hB.isClosed hOff).resolve_left
    intro hFalse
    obtain ⟨R,hR⟩ := hB.isBounded.subset_closedBall (0 : ℂ)
    let z := max R r + 1
    have hzPos : 0 ≤ z := hr.le.trans ((le_max_right R r).trans (by dsimp [z]; linarith))
    have hzNorm : dist (z : ℂ) 0 = z := by rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hzPos]
    have hzOut : (z : ℂ) ∈ (closedBall (0 : ℂ) r)ᶜ := by
      intro h
      have hz' : z ≤ r := by simpa only [mem_closedBall,hzNorm] using h
      linarith [le_max_right R r,show z = max R r+1 from rfl]
    have hzIn : z ≤ R := by simpa only [mem_closedBall,hzNorm] using hR (interior_subset (hFalse hzOut))
    linarith [le_max_left R r,show z = max R r+1 from rfl]
  have hBC : B ⊆ closedBall (0 : ℂ) r := fun _ hx => Classical.byContradiction (fun hn => hOutside hn hx)
  have hCB : closedBall (0 : ℂ) r ⊆ B := by
    rw [← closure_ball _ hr.ne']
    exact closure_minimal (hInside.trans interior_subset) hB.isClosed
  exact Subset.antisymm hBC hCB

include hz in
/-- An actual round rendered reference and the disjoint original outer
contour bound their literal compact annular shell. Its cyclic projection
extends to one actual open sheet in the original finite cut. The
compact shell retains both of its exact original frontier traces. -/
theorem exists_actual_round_rendered_cyclic_carrier
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (hDis : Disjoint f.trace g.trace) (hfIn : f.trace ⊆ interior (imageDomain Γ C))
    (hgIn : g.trace ⊆ interior (imageDomain Γ C))
    (L R : C(unitInterval,ℍ)) (γ : Γ) (hγ : γ ≠ 1)
    (hPrimitive : ∀ δ : Γ, ∀ n : ℕ, 2 ≤ n → δ ^ n ≠ γ)
    (hL : π ∘ L = f.map) (hR : π ∘ R = g.map)
    (hLend : L 1 = (γ : SL(2, ℝ)) • L 0) (hRend : R 1 = (γ : SL(2, ℝ)) • R 0) (r : ℝ) (hr : 0 < r) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let fK := cyclicLoop Γ γ L hLend
    let gK := cyclicLoop Γ γ R hRend
    ∀ (render : OrbitSurface K ≃ₜ PuncturedPlane),
      let fC := mapLoop (homeomorphMap render) fK
      let gC := mapLoop (homeomorphMap render) gK
      let c := mapLoop toPlane gC
      (mapLoop toPlane fC).trace = sphere (0 : ℂ) r →
      (∀ x ∈ c.trace, r < ‖x‖) →
      ∃ (E : DiskBoundedBy c) (V : Set (OrbitSurface K)),
        0 ∈ interior (range E.map) ∧ IsOpen V ∧ InjOn p V ∧
        p '' V ⊆ interior (imageDomain Γ C) ∧
        (fun x => (render x).val) ⁻¹' (range E.map \ ball 0 r) ⊆ V ∧
        IsCompact ((fun x => (render x).val) ⁻¹' (range E.map \ ball 0 r)) ∧
        frontier ((fun x => (render x).val) ⁻¹' (range E.map \ ball 0 r)) = fK.trace ∪ gK.trace := by
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let fK := cyclicLoop Γ γ L hLend
  let gK := cyclicLoop Γ γ R hRend
  dsimp only
  intro render
  let fC := mapLoop (homeomorphMap render) fK
  let gC := mapLoop (homeomorphMap render) gK
  change (mapLoop toPlane fC).trace = sphere (0 : ℂ) r →
    (∀ x ∈ (mapLoop toPlane gC).trace, r < ‖x‖) → _
  intro hRef hOuter
  have hfK : fK.Simple := SubgroupLoops.projectedLoop_simple K Γ hK f hf L
    (congrFun hL) (cyclicGenerator Γ γ) hLend
  have hgK : gK.Simple := SubgroupLoops.projectedLoop_simple K Γ hK g hg R
    (congrFun hR) (cyclicGenerator Γ γ) hRend
  obtain ⟨D,hD0,hDreg⟩ := essential_punctured_loop_has_jordan_disk fC
    (mapLoop_homeomorph_simple render fK hfK)
    (mapLoop_homeomorph_essential render fK (cyclicLoop_basedClass_ne_one Γ γ hγ L hLend))
  obtain ⟨E,hE0,_⟩ := essential_punctured_loop_has_jordan_disk gC
    (mapLoop_homeomorph_simple render gK hgK)
    (mapLoop_homeomorph_essential render gK (cyclicLoop_basedClass_ne_one Γ γ hγ R hRend))
  have hRound := original_round_jordan_disk_range D hr hRef hD0
  let : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hClosedE : IsClosed (range E.map) := (isCompact_range E.map.continuous).isClosed
  have hApart : Disjoint (closedBall (0 : ℂ) r) (frontier (range E.map)) := by
    rw [E.frontier_eq]
    exact disjoint_left.mpr fun x hx hTr => (hOuter x hTr).not_ge
      (by simpa only [mem_closedBall,dist_zero_right] using hx)
  have hNest : range D.map ⊆ interior (range E.map) := by
    rw [hRound]
    apply (preconnected_subset_interior_or_compl_of_frontier (convex_closedBall _ _).isPreconnected hClosedE hApart).resolve_right
    intro hn
    exact hn (mem_closedBall_self hr.le) (interior_subset hE0)
  obtain ⟨hCompact,hFront,_,V,hV,hAV,hIV,hOpenV⟩ :=
    exists_actual_open_cyclic_sheet_of_nested_rendered_disks Δ F z hz
      f g hf hg hDis hfIn hgIn L R γ hγ hPrimitive hL hR hLend hRend render D E hDreg hD0 hNest
  refine ⟨E,V,hE0,hV,hIV,hOpenV,?_,?_,?_⟩
  · simpa only [hRound,interior_closedBall _ hr.ne'] using hAV
  · simpa only [hRound,interior_closedBall _ hr.ne'] using hCompact
  · simpa only [hRound,interior_closedBall _ hr.ne'] using hFront

include hz in
/-- An actual round rendered reference and the disjoint original outer
contour bound their literal compact annular shell. Its cyclic projection
extends to one actual open sheet in the original finite cut. -/
theorem exists_actual_open_cyclic_sheet_of_round_rendered_reference
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (hDis : Disjoint f.trace g.trace) (hfIn : f.trace ⊆ interior (imageDomain Γ C))
    (hgIn : g.trace ⊆ interior (imageDomain Γ C))
    (L R : C(unitInterval,ℍ)) (γ : Γ) (hγ : γ ≠ 1)
    (hPrimitive : ∀ δ : Γ, ∀ n : ℕ, 2 ≤ n → δ ^ n ≠ γ)
    (hL : π ∘ L = f.map) (hR : π ∘ R = g.map)
    (hLend : L 1 = (γ : SL(2, ℝ)) • L 0) (hRend : R 1 = (γ : SL(2, ℝ)) • R 0) (r : ℝ) (hr : 0 < r) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let fK := cyclicLoop Γ γ L hLend
    let gK := cyclicLoop Γ γ R hRend
    ∀ (render : OrbitSurface K ≃ₜ PuncturedPlane),
      let fC := mapLoop (homeomorphMap render) fK
      let gC := mapLoop (homeomorphMap render) gK
      let c := mapLoop toPlane gC
      (mapLoop toPlane fC).trace = sphere (0 : ℂ) r →
      (∀ x ∈ c.trace, r < ‖x‖) →
      ∃ (E : DiskBoundedBy c) (V : Set (OrbitSurface K)),
        0 ∈ interior (range E.map) ∧ IsOpen V ∧ InjOn p V ∧
        p '' V ⊆ interior (imageDomain Γ C) ∧
        (fun x => (render x).val) ⁻¹' (range E.map \ ball 0 r) ⊆ V := by
  dsimp only
  intro render hRef hOuter
  obtain ⟨E,V,hE0,hV,hIV,hOpenV,hAV,_,_⟩ :=
    exists_actual_round_rendered_cyclic_carrier Δ F z hz f g hf hg hDis hfIn hgIn
      L R γ hγ hPrimitive hL hR hLend hRend r hr render hRef hOuter
  exact ⟨E,V,hE0,hV,hIV,hOpenV,hAV⟩

end WP.Spectral.RelativeGeodesic
