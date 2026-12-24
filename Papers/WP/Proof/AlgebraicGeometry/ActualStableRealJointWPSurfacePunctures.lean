import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceIso

/-! Finite marked points have dense complement. A genuine puncture makes the curve noncompact. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface

variable [Smooth C.prestable.projection]

theorem dense_punctured : Dense (punctured hr C : Set (Surface hr C)) := by
  intro x
  apply mem_closure_iff_nhds.mpr
  intro U hu
  obtain ⟨D, hd⟩ := covered hr C x
  let e := diskChart hr C D
  have hi := infinite_of_mem_nhds (e x) (e.image_mem_nhds (x := x) hd hu)
  obtain ⟨_, ⟨y, hy, rfl⟩, hn⟩ :=
    hi.exists_notMem_finite ((Set.finite_range (marked hr (C := C))).image e)
  exact ⟨y, hy, fun h => hn (Set.mem_image_of_mem e h)⟩

instance [NeZero n] : NoncompactSpace (punctured hr C) := by
  apply not_compactSpace_iff.mp
  intro hk
  have hc : IsCompact (punctured hr C : Set (Surface hr C)) :=
    isCompact_iff_compactSpace.mpr hk
  let x := marked hr (C := C) 0
  have hx : x ∈ closure (punctured hr C : Set (Surface hr C)) := dense_punctured hr C x
  rw [hc.isClosed.closure_eq] at hx
  exact hx ⟨0, rfl⟩

variable {C} {C' : StableMarkedCurveFamily G₀ g n} [Smooth C'.prestable.projection] (a : C ⟶ C')

def restrict (x : punctured hr C) : punctured hr C' :=
  ⟨transport hr a x.val, transport_punctured hr a x.property⟩

theorem restrict_holomorphic : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (restrict hr a) := by
  intro x
  have h := (contMDiffAt_subtype_iff (U := punctured hr C) (f := transport hr a)
    (x := x)).mpr (transport_holomorphic hr a x.val)
  apply contMDiffAt_iff.mpr
  exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h.continuousAt,
    (contMDiffAt_iff.mp h).2⟩

def puncturedIso : punctured hr C ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ punctured hr C' :=
  ⟨⟨restrict hr a, restrict hr (Groupoid.inv a), fun x => Subtype.ext (transport_left hr a x),
    fun x => Subtype.ext (transport_right hr a x)⟩, restrict_holomorphic hr a,
    restrict_holomorphic hr (Groupoid.inv a)⟩

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
