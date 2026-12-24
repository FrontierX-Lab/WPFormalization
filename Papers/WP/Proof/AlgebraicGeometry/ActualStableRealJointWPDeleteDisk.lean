import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeleteTranslation

/-! Peripheral monodromy in a smooth family under deletion of the first marked point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Deletion

open Sphere Function.Periodic Physical.Liouville
open scoped Real
local notation "p₀" => 2 * (π : ℂ) * Complex.I
local notation "SL₂" => SL(2, ℝ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
variable {C : StableMarkedCurveFamily G₀ g n} [Smooth C.prestable.projection]
local notation "Rₙ" => actualWPReference g n hr
local notation "Pₙ" => actualWPPeripheral g n hr
local notation "Raw" => BorderedWP.MarkedRepresentation Pₙ 0
variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n hr) 0}
local notation "Δ" => linearGroup (markedImage ρ)
local notation "π₁" => OrbitSurface.projection Δ
local notation "Fₙ" => actualWPStableFN g n hr 0 (fun _ => le_rfl)


open Collision (stable_succ dimension_succ)
open Clutch.Contract Tail
variable (B : Lift hr C) [Smooth B.source.prestable.projection]
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "D₁" => Deck (Subtype.val (actualWPReference g (n + 1) h₁))
variable {σ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ hr)) 0}
local notation "Γ₁" => linearGroup (markedImage σ)
local notation "π₀" => OrbitSurface.projection Γ₁

omit [Smooth C.prestable.projection] in
theorem contract_iso : IsIso B.contract := by
  let _ : IsIso B.c := keep_iso B.A hr (drop hr B.A) B.x inferInstance
  unfold Lift.contract
  infer_instance

omit [Smooth C.prestable.projection] in
theorem point_ordinary (t : Fin n) : B.point ≠ C.prestable.marks t := by
  let _ := contract_iso hr B
  intro h
  have he : B.source.prestable.marks 0 = B.source.prestable.marks t.succ :=
    (cancel_mono B.contract).mp (h.trans (B.marks t).symm)
  exact Fin.succ_ne_zero t (Orders.marks_injective (C := B.source) he.symm)

omit [Smooth C.prestable.projection] in
theorem matching_disks (t : Fin (n + 1)) :
    ∃ (D : Disk B.source.prestable.projection) (E : Disk C.prestable.projection),
      D.point 0 = B.source.prestable.marks t ∧ ∀ z, E.point z = D.point z ≫ B.contract := by
  obtain ⟨D,hd⟩ := Patch.exists_at h₁ (Drop.forget h₁) B.source (dimension_succ h₁)
    (StableReal.atlas h₁) (StableReal.atlas (stable_succ h₁))
    ⟨_,B.source.prestable.section_eq t⟩
  let _ := contract_iso hr B
  let E : Disk C.prestable.projection :=
    { U := D.disk.U
      affine := D.disk.affine
      j := D.disk.j ≫ B.contract
      immersion := by infer_instance
      A := {D.disk.A with base := by rw [D.disk.A.base,Category.assoc,B.over_base]}
      c := D.disk.c
      r := D.disk.r
      pos := D.disk.pos
      inside := D.disk.inside }
  exact ⟨D.disk,E,hd,fun _ => (Category.assoc _ _ _).symm⟩

end Deletion
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
