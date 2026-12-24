import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickPointContinuity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSeparating

/-! Retaining the moving point above a smooth source gives an ordinary disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

open Surface
variable (U : UniformizesCurves hr)


local notation "Q" => source hr


open WP.Geometry.Prestable WP.Geometry.SectionConormal Tail
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable {h : 2 < 2 * 0 + n} (V₀ : UniformizesCurves h)
    (C : StableMarkedCurveFamily k₀ 0 3) [Smooth C.prestable.projection]
    (s : unit k₀ ≅ markedCotangent C 0) (M : SourceMetric h)

local notation "Q₀" => source h
local notation "I₀" => Index (families (stable_succ h))
local notation "d₊" => WP.dimension 0 (n + 1)

open Sphere Metric WP.Geometry.ComponentStability
open scoped Manifold

variable (R : StableMarkedCurveFamily k₀ 0 n) [Smooth R.prestable.projection]


open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
local notation "U₃" => genusZero_uniformizes h₃
local notation "Δ₀" => linearGroup (markedImage (Classical.choose ((U₃) C)))
local notation "J₃" => develop h₃ (U₃) C
local notation "L₀" => loc h₃ C false

open Clutch.Contract
variable {B : StableMarkedCurveFamily k₀ 0 n} (A : Lift h B)


theorem smooth_old (hs : Smooth A.source.prestable.projection) :
    Smooth B.prestable.projection ∧ ∀ j, A.point ≠ B.prestable.marks j := by
  let _ : IsIso A.c := keep_iso A.A h (drop h A.A) A.x hs
  let _ : IsIso A.contract := by unfold Lift.contract; infer_instance
  have hp : B.prestable.projection = inv A.contract ≫ A.source.prestable.projection := by
    rw [← A.over_base,IsIso.inv_hom_id_assoc]
  refine ⟨by rw [hp]; infer_instance,?_⟩
  intro j he
  have ht : A.source.prestable.marks 0 = A.source.prestable.marks j.succ :=
    (cancel_mono A.contract).mp (he.trans (A.marks j).symm)
  exact Fin.succ_ne_zero j (Orders.marks_injective (C := A.source) ht.symm)

theorem chart_disk (A : Lift h B) [Smooth B.prestable.projection]
    (ho : ∀ j, A.point ≠ B.prestable.marks j) :
    ∃ D : Patch (forget h) B, D.disk.point 0 = A.point ∧
      Nonempty (A.source ⟶ (Q₀).curve D.i (D.a 0)) := by
  obtain ⟨D,hD⟩ := Patch.exists_at h (forget h) B (Collision.dimension_succ h)
    (StableReal.atlas h) (StableReal.atlas (Collision.stable_succ h)) ⟨A.point,A.section_eq⟩
  change D.disk.point 0 = A.point at hD
  have h₀ := mem_closedBall_self (x := (0 : ℂ)) D.disk.pos.le
  let G := Vertical.overPoint (forget h) D.i D.u (D.lands 0) (D.projects 0 h₀)
  have hg : G.point = D.disk.point 0 := D.position 0 h₀
  obtain ⟨a,_,_⟩ := A.free_unique (B' := G) (hg.trans hD).symm (A.unchanged ho)
    (G.unchanged fun j he => ho j ((hg.trans hD).symm.trans he))
  exact ⟨D,hD,⟨a⟩⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
