import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferDouble

/-! Recursive pullback of corrected closed forms, retaining every unused marked direction. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff
open ComplexEtale Pieces Forget Forget.Descent
open Collision (stable_succ)

namespace Transfer

open Drop Physical OpenSmoothChartArrows MeasureTheory WP.External
variable {g n p : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "R₁" => comparisons hr₁
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "Z₁" => realDiagram R₁
local notation "V₀" => cover hr
local notation "T₀" => markedProjection hr
local notation "d₀" => WP.dimension g (n + 1)

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open WP.External.TopPairing
local notation "J₀" => Index (families hr₁)
local notation "V" => RealModel d₀
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "A₁" => Cutoffs.connection (FiniteCover.cutoffs (fullCover hr)) (R₁)

open Function WP.Analysis.DifferentialPolynomials
local notation "Z₀" => realDiagram (comparisons hr)
local notation "C₀" => sourceConnections hr

abbrev ClosedTwo (hr : 2 < 2 * g + n) := (realDiagram (comparisons hr)).closedForms 2

def regard : ClosedTwo hr →ₗ[ℝ] Carrier hr :=
  (DirectSum.lof ℝ ℕ (Z₀).evenClass 1).comp ((Z₀).exactForms 2).mkQ

def project (i : Fin n) (ε t : ℝ) (w : ClosedTwo hr) : ClosedTwo hr₁ :=
  promote (inside hr) ((T₀).map.closed 2 w + t • (-cotangentForm (localized hr i ε)))

def tagBase (e : Fin p → Fin n) (w : ClosedTwo hr) (L : Fin p → ℝ) : Carrier hr :=
  ((2 * Real.pi ^ 2) • kappa₁ hr + regard hr w) +
    ∑ k, (L k ^ 2 / 2) • Joint.marked hr (e k)

def tagSource (e : Fin p → Fin n) (w : ClosedTwo hr) (L : Fin p → ℝ) (i : Fin n)
    (ε t : ℝ) : (Y₀).closedForms 2 :=
  ((2 * Real.pi ^ 2) • cotangentForm (sourceLog hr) +
    ((T₀).map.closed 2 w + t • (-cotangentForm (localized hr i ε)))) +
    ∑ k, (L k ^ 2 / 2) • cotangentForm (C₀ (e k).succ)

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the graded quotient structures for the two rings.
set_option maxHeartbeats 1500000 in
-- The canonical charts and their smaller open domains carry different ring instances.
theorem lift_tags (e : Fin p → Fin n) (w : ClosedTwo hr) (L : Fin p → ℝ)
    (i : Fin n) (ε t : ℝ) :
    lifted hr (tagSource hr e w L i ε t) =
      tagBase hr₁ (Fin.succ ∘ e) (project hr i ε t w) L := by
  rw [tagSource,tagBase,map_add,map_add,map_smul,lifted_log,map_sum]
  have hm (k : Fin p) :
      lifted hr ((L k ^ 2 / 2) • cotangentForm (C₀ (e k).succ)) =
      (L k ^ 2 / 2) • Joint.marked hr₁ ((Fin.succ ∘ e) k) := by
    rw [map_smul,lifted_psi]
    rfl
  simp_rw [hm]
  rfl

structure State (g p : ℕ) where
  m : ℕ
  hs : 2 < 2 * g + m
  e : Fin p → Fin m
  valid : Function.Injective e
  w : ClosedTwo hs

def first : State g n := ⟨n,hr,id,injective_id,0⟩

def State.up (B : State g p) (i : Fin p) (ε t : ℝ) : State g p :=
  ⟨B.m + 1,stable_succ B.hs,Fin.succ ∘ B.e,Fin.succ_injective _ |>.comp B.valid,
    project B.hs (B.e i) ε t B.w⟩

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
