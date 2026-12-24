import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreChartIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDiskSystem

/-! The disk weights descend to a partition of unity on the open orbit surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function _root_.Topology MeasureTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Liouville
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex

namespace Surface

open Metric
local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)
    [Smooth C.prestable.projection] (S : Forget.Fibre.System (Drop.forget hr) C)
    {G : SurfaceGroup} (K : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface G)
local notation "Γ₀" => linearGroup G
local notation "μ₀" => OrbitSurface.area (linearGroup G)

def measuredDisk (i : Fin S.size) :
    OpenPartialHomeomorph (FilledPoint Γ₀) ℂ :=
  K.symm.toHomeomorph.toOpenPartialHomeomorph.trans (diskChart hr C (S.disk i))

def globalWeight (i : Fin S.size) (p : OrbitSurface Γ₀) : ℝ :=
  (S.disk i).cutoff ((K.symm (oldPoint Γ₀ p)).point) / S.total ((K.symm (oldPoint Γ₀ p)).point)

theorem globalWeight_sum (p : OrbitSurface Γ₀) : ∑ i, globalWeight hr C S K i p = 1 := by
  simp only [globalWeight, ← Finset.sum_div]
  exact div_self (S.total_pos (K.symm (oldPoint Γ₀ p)).ground).ne'

theorem globalWeight_nonneg (i : Fin S.size) (p : OrbitSurface Γ₀) :
    0 ≤ globalWeight hr C S K i p :=
  div_nonneg ((S.disk i).cutoff_nonneg _) (S.total_pos (K.symm (oldPoint Γ₀ p)).ground).le

theorem globalWeight_le (i : Fin S.size) (p : OrbitSurface Γ₀) :
    globalWeight hr C S K i p ≤ 1 := by
  rw [← globalWeight_sum hr C S K p]
  exact Finset.single_le_sum (f := fun j => globalWeight hr C S K j p)
    (fun j _ => globalWeight_nonneg hr C S K j p) (Finset.mem_univ i)

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
