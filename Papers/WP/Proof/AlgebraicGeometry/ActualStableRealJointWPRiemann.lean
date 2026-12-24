import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurface

/-! Smooth stable algebraic curves give complex manifolds via their disk atlas. -/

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

theorem covered (x : Surface hr C) : ∃ D : Disk C.prestable.projection, D.inner x.point := by
  obtain ⟨S⟩ := Drop.disk_system hr C
  obtain ⟨i, z, hz, he⟩ := S.covers ⟨x.point, x.ground⟩
  let D := (S.patch i).disk
  exact ⟨D, z, ball_subset_ball (by linarith [D.pos] : D.r / 4 ≤ D.r) hz, he⟩

def core : ChartedSpaceCore ℂ (Surface hr C) where
  atlas := Set.range (fun D : Disk C.prestable.projection => localEquiv hr D)
  chartAt x := localEquiv hr (covered hr C x).choose
  mem_chart_source x := (covered hr C x).choose_spec
  chart_mem_atlas x := ⟨_, rfl⟩
  open_source := by
    rintro _ _ ⟨D, rfl⟩ ⟨E, rfl⟩
    rw [transition_domain]
    exact D.overlap_open E
  continuousOn_toFun := by
    rintro _ _ ⟨D, rfl⟩ ⟨E, rfl⟩ z hz
    exact (analytic_transition hr D E hz).continuousAt.continuousWithinAt

instance : TopologicalSpace (Surface hr C) := (core hr C).toTopologicalSpace
instance : ChartedSpace ℂ (Surface hr C) := (core hr C).toChartedSpace

def diskChart (D : Disk C.prestable.projection) : OpenPartialHomeomorph (Surface hr C) ℂ :=
  (core hr C).openPartialHomeomorph (localEquiv hr D) ⟨D, rfl⟩

theorem in_atlas (D : Disk C.prestable.projection) :
    diskChart hr C D ∈ _root_.atlas ℂ (Surface hr C) :=
  Set.mem_iUnion.mpr ⟨localEquiv hr D, Set.mem_iUnion.mpr ⟨⟨D, rfl⟩, rfl⟩⟩

theorem atlas_disk {e : OpenPartialHomeomorph (Surface hr C) ℂ}
    (h : e ∈ _root_.atlas ℂ (Surface hr C)) : ∃ D, e = diskChart hr C D := by
  obtain ⟨f, hf⟩ := Set.mem_iUnion.mp h
  obtain ⟨⟨D, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hf
  exact ⟨D, rfl⟩

instance : IsManifold 𝓘(ℂ, ℂ) ∞ (Surface hr C) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨D, rfl⟩ := atlas_disk hr C he
  obtain ⟨E, rfl⟩ := atlas_disk hr C he'
  intro z hz
  exact (analytic_transition hr D E hz.1).contDiffAt.contDiffWithinAt

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
