import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FunnelWallCollar
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CyclicFunnelPushIn

/-! The whole inwardly truncated funnel supports the deformation inside a
larger open cyclic chart. Its closure is an actual closed tail of that chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open Axial Classification CyclicCoordinates PrimitiveAxisBridge FreeLoops
open WP.Geometry.HyperbolicCollar WP.External.HyperbolicPacking
open WP.V5.Stage1.CompactCoreBoundary WP.V5.Stage1.FermiCollar
open WP.V5.Local.FunnelConfinement WP.V5.Local.FunnelMover

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The ambient closure of an original truncated open funnel is exactly its
closed truncated cylindrical tail, including the original interface circle.
The other walls contribute no extra accumulation points. -/
theorem actual_core_cyclic_tail_support_closure
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (o : ℍ) (ho : o ∈ interior C)
    (x : ℍ) (hx : x ∉ C)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (sign : ℝ) (hs : sign ≠ 0)
    (hOuter :
      cyclicInclusion Γ γ '' actualCyclicFunnel (Subgroup.zpowers (γ : SL(2, ℝ))) γ hγ rfl sign =
        connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x))
    (hAxis : range (hyperbolicAxis γ hγ) =
      frontier (connectedComponentIn (OrbitSurface.projection Γ ⁻¹'
        connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x)) x))
    (b : ℝ) (hb : b ≤ 0) :
    let Z := Subgroup.zpowers (γ : SL(2, ℝ))
    let j := cyclicInclusion Γ γ
    let r := fun q => sign * actualCyclicRadius Z γ hγ rfl q
    closure (j '' {q | b < r q}) = j '' {q | b ≤ r q} := by
  let Z := Subgroup.zpowers (γ : SL(2, ℝ))
  let j := cyclicInclusion Γ γ
  let r := fun q => sign * actualCyclicRadius Z γ hγ rfl q
  let e := actualFunnelCoordinates Z γ hγ rfl sign hs
  let P := AddCircle (translationLength (γ : SL(2, ℝ)))
  let : Fact (0 < translationLength (γ : SL(2, ℝ))) := ⟨translationLength_pos γ hγ⟩
  have hE (S : Set ℝ) : {q | r q ∈ S} = e ⁻¹' ((univ : Set P) ×ˢ S) := by
    ext q
    change r q ∈ S ↔ (e q).1 ∈ (univ : Set P) ∧ (e q).2 ∈ S
    rw [show (e q).2 = r q from actualFunnelCoordinates_radius Z γ hγ rfl sign hs q]
    simp
  have hStrip : IsCompact {q | b ≤ r q ∧ r q ≤ 0} := by
    change IsCompact {q | r q ∈ Icc b 0}
    rw [hE, ← Homeomorph.image_symm]
    exact (isCompact_univ.prod isCompact_Icc).image e.symm.continuous
  have hPreClosure : closure {q | b < r q} = {q | b ≤ r q} := by
    change closure {q | r q ∈ Ioi b} = {q | r q ∈ Ici b}
    rw [hE, hE, ← e.preimage_closure, closure_prod_eq, closure_univ, closure_Ioi]
  let F := connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x)
  change j '' {q | 0 < r q} = F at hOuter
  have hClF : closure F = F ∪ j '' {q | r q = 0} := by
    rw [actual_core_funnel_closure Γ C hInv hc hconv hgeo hB o ho x hx,
      cyclic_funnel_zero_section_trace Γ γ hγ sign hs, hAxis]
  have hCl : IsClosed (j '' {q | b ≤ r q}) := by
    have hDecomp : j '' {q | b ≤ r q} = closure F ∪ j '' {q | b ≤ r q ∧ r q ≤ 0} := by
      rw [hClF, ← hOuter]
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        rcases le_or_gt (r q) 0 with h | h
        · exact Or.inr ⟨q, ⟨hq, h⟩, rfl⟩
        · exact Or.inl (Or.inl ⟨q, h, rfl⟩)
      · rintro ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
        · exact ⟨q, hb.trans hq.le, rfl⟩
        · refine ⟨q, ?_, rfl⟩
          change b ≤ r q
          rw [show r q = 0 from hq]
          exact hb
        · exact ⟨q, hq.1, rfl⟩
    rw [hDecomp]
    exact isClosed_closure.union (hStrip.image j.continuous).isClosed
  have hsub : {q | b < r q} ⊆ {q | b ≤ r q} := fun q h => (show b < r q from h).le
  refine (closure_minimal (image_mono hsub) hCl).antisymm ?_
  rw [← hPreClosure]
  exact image_closure_subset_closure_image j.continuous


local notation:max "r[" g ", " h ", " s "]" =>
  fun q => s * actualCyclicRadius (Subgroup.zpowers (g : SL(2, ℝ))) g h rfl q
local notation:max "F[" C "; " x "]" =>
  connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x)
local notation:max "L[" C "; " x "]" =>
  connectedComponentIn (OrbitSurface.projection Γ ⁻¹' F[C; x]) x
local notation:max "w[" g "]" =>
  Real.arsinh (1 / Real.sinh (translationLength (g : SL(2, ℝ)) / 2))

/-- The actual extended collars of distinct native funnels have disjoint
ambient images. Their nonpositive radii stay in the disjoint ordinary
standard collars of their actual primitive walls. -/
theorem actual_core_funnel_extended_collars_disjoint
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C)
    (x y : ℍ) (hx : x ∉ C) (hy : y ∉ C) (hne : F[C; x] ≠ F[C; y])
    (γ δ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (s t a b : ℝ)
    (hγPrim : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ)
    (hδPrim : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ δ)
    (hγAxis : range (hyperbolicAxis γ hγ) = frontier (L[C; x]))
    (hδAxis : range (hyperbolicAxis δ hδ) = frontier (L[C; y]))
    (hγOuter : cyclicInclusion Γ γ '' {q | 0 < (r[γ, hγ, s]) q} = F[C; x])
    (hδOuter : cyclicInclusion Γ δ '' {q | 0 < (r[δ, hδ, t]) q} = F[C; y])
    (hγInner : ∀ q, a < (r[γ, hγ, s]) q → (r[γ, hγ, s]) q ≤ 0 →
      cyclicInclusion Γ γ q ∈ imageDomain Γ C)
    (hδInner : ∀ q, b < (r[δ, hδ, t]) q → (r[δ, hδ, t]) q ≤ 0 →
      cyclicInclusion Γ δ q ∈ imageDomain Γ C)
    (hγBound : ∀ q, a < (r[γ, hγ, s]) q → (r[γ, hγ, s]) q ≤ 0 →
      infDist (cyclicInclusion Γ γ q) (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) <
        w[γ])
    (hδBound : ∀ q, b < (r[δ, hδ, t]) q → (r[δ, hδ, t]) q ≤ 0 →
      infDist (cyclicInclusion Γ δ q) (OrbitSurface.projection Γ '' range (hyperbolicAxis δ hδ)) <
        w[δ]) :
    Disjoint (cyclicInclusion Γ γ '' {q | a < (r[γ, hγ, s]) q})
      (cyclicInclusion Γ δ '' {q | b < (r[δ, hδ, t]) q}) := by
  let D := imageDomain Γ C
  let P := OrbitSurface.projection Γ
  obtain ⟨i, hxi, hi⟩ := exists_root_component_wall C hc hconv hgeo o ho x hx
  obtain ⟨k, hyk, hk⟩ := exists_root_component_wall C hc hconv hgeo o ho y hy
  have hxiA : range (hyperbolicAxis γ hγ) = i.val := by
    rw [hγAxis, actual_exterior_lift_component Γ C hInv x hx, hi, frontier_wallOutside]
  have hykA : range (hyperbolicAxis δ hδ) = k.val := by
    rw [hδAxis, actual_exterior_lift_component Γ C hInv y hy, hk, frontier_wallOutside]
  have hAxesDis : Disjoint (P '' range (hyperbolicAxis γ hγ))
      (P '' range (hyperbolicAxis δ hδ)) := by
    rw [hxiA, hykA, disjoint_left]
    rintro v ⟨q, hq, rfl⟩ ⟨r, hr, hr'⟩
    apply hne
    rw [← projected_wallOutside_eq_component Γ C hInv hc hconv o ho i x hxi,
      ← projected_wallOutside_eq_component Γ C hInv hc hconv o ho k y hyk]
    exact wallOutside_image_eq_of_wall_collision Γ C hInv hc hconv hgeo o ho i k hq hr hr'.symm
  let u := primitiveAxis Γ γ hγ hγPrim
  let v := primitiveAxis Γ δ hδ hδPrim
  have hu := primitiveLoop_simple_of_period_inj Γ u
    (boundary_axis_injOn Γ C hInv hgeo u (hxiA ▸ i.property.choose_spec.2))
  have hv := primitiveLoop_simple_of_period_inj Γ v
    (boundary_axis_injOn Γ C hInv hgeo v (hykA ▸ k.property.choose_spec.2))
  have hTubes := primitiveAxis_standard_collars_disjoint Γ u v hu hv hAxesDis
  rw [disjoint_left]
  rintro z ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
  by_cases hpOut : 0 < (r[γ, hγ, s]) p
  · have hpComp : cyclicInclusion Γ γ p ∈ F[C; x] :=
      hγOuter ▸ mem_image_of_mem (cyclicInclusion Γ γ) hpOut
    by_cases hqOut : 0 < (r[δ, hδ, t]) q
    · have hqComp : cyclicInclusion Γ δ q ∈ F[C; y] :=
        hδOuter ▸ mem_image_of_mem (cyclicInclusion Γ δ) hqOut
      exact hne ((connectedComponentIn_eq hpComp).trans (connectedComponentIn_eq (he ▸ hqComp)).symm)
    · exact (connectedComponentIn_subset _ _ hpComp) (he ▸ hδInner q hq (le_of_not_gt hqOut))
  by_cases hqOut : 0 < (r[δ, hδ, t]) q
  · have hqComp : cyclicInclusion Γ δ q ∈ F[C; y] :=
      hδOuter ▸ mem_image_of_mem (cyclicInclusion Γ δ) hqOut
    exact (connectedComponentIn_subset _ _ hqComp)
      (he.symm ▸ hγInner p hp (le_of_not_gt hpOut))
  exact Set.disjoint_left.mp hTubes
    (hγBound p hp (le_of_not_gt hpOut)) (he ▸ hδBound q hq (le_of_not_gt hqOut))


/-- Every actual exterior component has exactly its own physical projected
wall as frontier. -/
theorem actual_core_funnel_frontier
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (o : ℍ) (ho : o ∈ interior C)
    (x : ℍ) (hx : x ∉ C) :
    frontier F[C; x] = OrbitSurface.projection Γ '' frontier L[C; x] := by
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  have hFOpen : IsOpen F[C; x] := (imageDomain_closed Γ C hInv hc).isOpen_compl.connectedComponentIn
  obtain ⟨i, _, hi⟩ := exists_root_component_wall C hc hconv hgeo o ho x hx
  rw [hFOpen.frontier_eq, actual_core_funnel_closure Γ C hInv hc hconv hgeo hB o ho x hx,
    actual_exterior_lift_component Γ C hInv x hx, hi, frontier_wallOutside C o ho i]
  have hsub : OrbitSurface.projection Γ '' i.val ⊆ imageDomain Γ C :=
    image_mono (i.property.choose_spec.2.trans hc.frontier_subset)
  ext p
  constructor
  · rintro ⟨h | h, hn⟩
    · exact (hn h).elim
    · exact h
  · intro h
    exact ⟨Or.inr h, fun hF => (connectedComponentIn_subset _ _ hF) (hsub h)⟩

/-- Compactness of the physical frontier makes the actual native exterior
funnel family finite. Their literal frontier traces give an injection into
the existing finite catalogue of original primitive core walls. -/
theorem finite_actual_core_funnel_components
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (o : ℍ) (ho : o ∈ interior C) :
    (range fun p : ↥((imageDomain Γ C)ᶜ) =>
      connectedComponentIn (imageDomain Γ C)ᶜ p.val).Finite := by
  let P := OrbitSurface.projection Γ
  let D := imageDomain Γ C
  let K := range fun p : ↥(Dᶜ) => connectedComponentIn Dᶜ p.val
  let N := boundaryClasses Γ C hInv hc hgeo hB
  have hLift (A : Set (OrbitSurface Γ)) (hA : A ∈ K) : ∃ x : ℍ, x ∉ C ∧ F[C; x] = A := by
    obtain ⟨p, rfl⟩ := hA
    obtain ⟨x, hx⟩ := OrbitSurface.projection_surjective Γ p.val
    have hxD : P x ∈ Dᶜ := by
      change OrbitSurface.projection Γ x ∈ Dᶜ
      rw [hx]
      exact p.property
    have hxC : x ∉ C := by
      change x ∈ P ⁻¹' Dᶜ at hxD
      rwa [preimage_compl, preimage_imageDomain Γ C hInv] at hxD
    exact ⟨x, hxC, congrArg (connectedComponentIn Dᶜ) hx⟩
  refine Set.Finite.of_injOn (f := frontier) (t := Classes.trace Γ '' (N : Set _)) ?_ ?_
    ((Finset.finite_toSet N).image _)
  · intro A hA
    obtain ⟨x, hx, rfl⟩ := hLift A hA
    obtain ⟨γ, hγ, _, _, _, hPrim, hd, _⟩ :=
      actual_core_funnel_model_with_primitive Γ C hInv hc hconv hgeo hB o ho x hx
    let u := primitiveAxis Γ γ hγ hPrim
    let c := Classes.classOf Γ u
    have hTrace : Classes.trace Γ c = frontier F[C; x] := by
      rw [Classes.trace_classOf, actual_core_funnel_frontier Γ C hInv hc hconv hgeo hB o ho x hx]
      exact congrArg (fun S : Set ℍ => P '' S) hd
    refine ⟨c, ?_, hTrace⟩
    apply (mem_boundaryClasses Γ C hInv hc hgeo hB c).mpr
    rw [hTrace, actual_core_funnel_frontier Γ C hInv hc hconv hgeo hB o ho x hx,
      ← WP.V5.Stage1.CompactCoreBoundary.projected_frontier_eq Γ C hInv]
    obtain ⟨i, _, hi⟩ := exists_root_component_wall C hc hconv hgeo o ho x hx
    rw [actual_exterior_lift_component Γ C hInv x hx, hi, frontier_wallOutside C o ho i]
    exact image_mono i.property.choose_spec.2
  · intro A hA B hB' hFront
    obtain ⟨x, hx, rfl⟩ := hLift A hA
    obtain ⟨y, hy, rfl⟩ := hLift B hB'
    obtain ⟨i, hxi, hi⟩ := exists_root_component_wall C hc hconv hgeo o ho x hx
    obtain ⟨k, hyk, hk⟩ := exists_root_component_wall C hc hconv hgeo o ho y hy
    rw [actual_core_funnel_frontier Γ C hInv hc hconv hgeo hB o ho x hx,
      actual_core_funnel_frontier Γ C hInv hc hconv hgeo hB o ho y hy,
      actual_exterior_lift_component Γ C hInv x hx, hi,
      actual_exterior_lift_component Γ C hInv y hy, hk,
      frontier_wallOutside C o ho i, frontier_wallOutside C o ho k] at hFront
    have hiNE : i.val.Nonempty := by
      obtain ⟨Q, hQ, _⟩ := i.property
      exact ⟨conjugateAxis Q 0, hQ ▸ mem_range_self 0⟩
    obtain ⟨z, hz⟩ := hiNE
    obtain ⟨v, hv, hEq⟩ : P z ∈ P '' k.val := hFront ▸ mem_image_of_mem P hz
    rw [← projected_wallOutside_eq_component Γ C hInv hc hconv o ho i x hxi,
      ← projected_wallOutside_eq_component Γ C hInv hc hconv o ho k y hyk]
    exact wallOutside_image_eq_of_wall_collision Γ C hInv hc hconv hgeo o ho i k hz hv hEq.symm

end WP.V5.Local.ConformalWitness.AnchoredHull
