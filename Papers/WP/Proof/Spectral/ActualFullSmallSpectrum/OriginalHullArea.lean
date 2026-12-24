import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspHullCut

/-! The canonical convex hull of a smooth sign domain on the original
quotient is a literal finite-cut piece with positive integral Euler area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1 WP.V5.Stage1.CyclicMetric WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness.AnchoredHull WP.V5.Stage1.DenseCuspZero

/-- Inclusion of original regions with a common lifted basepoint preserves
all their original deck elements. -/
theorem actual_componentGroup_mono
    (Δ : Subgroup SL(2, ℝ)) {D E : Set (OrbitSurface Δ)} (hDE : D ⊆ E)
    (x : ℍ) (hx : OrbitSurface.projection Δ x ∈ D) :
    componentGroup Δ D x ≤ componentGroup Δ E x := by
  intro a ha
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp ha
  let H := connectedComponentIn (OrbitSurface.projection Δ ⁻¹' D) x
  let K := connectedComponentIn (OrbitSurface.projection Δ ⁻¹' E) x
  have hxH : x ∈ H := mem_connectedComponentIn hx
  have hHK : H ⊆ K := connectedComponentIn_mono x (preimage_mono hDE)
  have hgx : g • x ∈ H := by
    have he : (fun z : ℍ => g • z) '' H = H := hg
    exact he ▸ mem_image_of_mem _ hxH
  exact Subgroup.mem_map.mpr
    ⟨g, mem_component_stabilizer_of_point Δ E x g x (hHK hxH) (hHK hgx), rfl⟩

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)

local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Monotonicity of the projected convex hull uses the same effective deck
group and the same lifted basepoint throughout. -/
theorem actual_projected_original_hull_mono
    {D E : Set (OrbitSurface l.group)} (hDE : D ⊆ E)
    (x : ℍ) (hx : OrbitSurface.projection l.group x ∈ D) :
    OrbitSurface.projection l.group '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x) ⊆
      OrbitSurface.projection l.group '' CoreCover.coreDomain (originalDomainPSLGroup Γ l E x) := by
  apply image_mono
  apply CoreCover.coreDomain_mono
  have hSub := actual_componentGroup_mono l.group hDE x hx
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨a.val, hSub a.property⟩, rfl⟩

/-- The original projected hull has regular closed carrier, null frontier,
and a positive integer multiple of the Gauss–Bonnet area unit. -/
theorem actual_original_hull_regular_euler_area
    (hf : OrbitSurface.area l.group univ ≠ ⊤)
    (D : Set (OrbitSurface l.group)) (x : ℍ) (hx : OrbitSurface.projection l.group x ∈ D)
    (hD : IsOpen D) (hConn : IsConnected D) (hCompact : IsCompact (closure D))
    (hSmooth : HasNativeSmoothBoundary l.group D)
    (hNon : ¬ IsCyclic (componentGroup l.group D x)) :
    let Y := OrbitSurface.projection l.group '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x)
    closure (interior Y) = Y ∧ OrbitSurface.area l.group (interior Y) = OrbitSurface.area l.group Y ∧
      ∃ n : ℕ, 0 < n ∧ OrbitSurface.area l.group Y = ENNReal.ofReal (2 * Real.pi * (n : ℝ)) := by
  intro Y
  obtain ⟨F, z, hz, hs, hd, hFront, hInt, hY, hArea, _⟩ :=
    actual_original_hull_is_closed_cut_piece Γ l D x hx hD hConn hCompact hSmooth hNon
  have hYReg : closure (interior Y) = Y := by
    rw [hInt, RegionCompletion.closure_ambientComponentImage l.group F z hz hs hd]
    exact hY.symm
  have hZero : OrbitSurface.area l.group (frontier Y) = 0 := by
    rw [hFront]
    exact MarkedCut.cutTrace_area_zero l.group F
  have hAreaInt : OrbitSurface.area l.group (interior Y) = OrbitSurface.area l.group Y := by
    have hClosed : IsClosed Y := hYReg ▸ isClosed_closure
    have he := measure_sdiff_null' (s₁ := Y)
      (measure_mono_null (μ := OrbitSurface.area l.group) inter_subset_right hZero)
    have hEq : Y \ frontier Y = interior Y :=
      (congrArg (fun S => S \ frontier Y) hClosed.closure_eq.symm).trans (closure_sdiff_frontier Y)
    rwa [hEq] at he
  let B := OriginalBD.borderedGeometry l.group F z hz hf hs hd
  let H := pieceGroup l.group F z
  let C := pieceDomain l.group F z
  have hB : B.surface.area univ = ENNReal.ofReal (2 * Real.pi * (B.negativeEuler : ℝ)) :=
    B.gauss_bonnet
  have hBPos : 0 < B.surface.area univ := OriginalBD.original_area_pos l.group F z hz hf hs hd
  have hPos : 0 < B.negativeEuler := by
    by_contra! h
    have hZ : B.negativeEuler = 0 := Nat.eq_zero_of_le_zero h
    rw [hB, hZ, Nat.cast_zero, mul_zero, ENNReal.ofReal_zero] at hBPos
    exact (lt_irrefl _ hBPos)
  refine ⟨hYReg, hAreaInt, B.negativeEuler, hPos, ?_⟩
  have hCanonical : B.surface.area univ = OrbitSurface.area H (imageDomain H C) :=
    canonicalArea_univ H C (pieceDomain_invariant l.group F z) (pieceDomain_closed l.group F z)
  exact hArea.trans (hCanonical.symm.trans hB)

end WP.V5.Spectral.Classical
