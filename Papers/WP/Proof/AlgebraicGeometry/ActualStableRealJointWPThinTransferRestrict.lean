import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferTags

/-! Restrict every unused marked direction to the actual collision divisor. -/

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

private theorem tag_algebra {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (f : A →+* B) (hf : ∀ (s : ℝ) (x : A), f (s • x) = s • f x)
    (e K : B) (k w : A) (P : Fin p → B) (q : Fin p → A)
    (i : Fin p) (L : Fin p → ℝ) (r x : ℝ) (hi : L i = 0)
    (h : e * K = e * f k) (h' : e * (-e) = e * f (q i))
    (ht : ∀ j, i ≠ j → e * P j = e * f (q j)) :
    e * (((r • K + f w) + ∑ j, (L j ^ 2 / 2) • P j) + (x ^ 2 / 2) • (-e)) =
      e * f ((r • k + w) + ∑ j, (update L i x j ^ 2 / 2) • q j) := by
  rw [← Finset.sum_erase_add _ (fun j => (L j ^ 2 / 2) • P j) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => (update L i x j ^ 2 / 2) • q j) (Finset.mem_univ i),
    hi,update_self,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div,zero_smul,add_zero,← add_assoc]
  simp only [map_add,map_sum,hf,mul_add,mul_smul_comm,h,h',Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun j hj => by
    rw [update_of_ne (Finset.mem_erase.mp hj).1,ht _ (Finset.mem_erase.mp hj).1.symm]

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the graded quotient structures for the two rings.
set_option maxHeartbeats 1500000 in
-- The canonical charts and their smaller open domains carry different ring instances.
theorem tag_restrict (e : Fin p → Fin n) (he : Function.Injective e)
    (w : ClosedTwo hr) (L : Fin p → ℝ) (i : Fin p) (hi : L i = 0) (x : ℝ) :
    collisionClass hr (e i) *
      (tagUpper hr e w L + (x ^ 2 / 2) • (-collisionClass hr (e i))) =
    collisionClass hr (e i) * (T₀).map.pull (tagBase hr e w (update L i x)) :=
  @tag_algebra p _ _ (ring hr) (algebra hr) (Y₀).evenCohomologyCommRing
    (Y₀).evenCohomologyAlgebra (T₀).map.pull (pull_scalar (T₀).map)
    (collisionClass hr (e i)) (sourceLog hr).inEvenRing (kappa₁ hr) (regard hr w)
    (fun j => (C₀ (e j).succ).inEvenRing) (fun j => Joint.marked hr (e j))
    i L (2 * Real.pi ^ 2) x hi (collision_kappa hr (e i)) (collision_square hr (e i))
    (fun j hj => collision_marked hr (e i) (e j) (he.ne hj))

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
