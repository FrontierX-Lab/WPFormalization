import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferDerivative

/-! Collapse any distinct marked box to ordered compact top powers. -/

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

open Sweep
variable (ε : ℝ)

theorem ordered (q : List (Fin n × ℝ)) (hd : (q.map Prod.fst).Nodup)
    (L : Fin n → ℝ) (hz : ∀ k ∈ q.map Prod.fst, L k = 0) :
    Transfer.iterate hr ε q (fun B => B.mass L) =
      boxIntegral (boundaryValue g n) q L := by
  induction q generalizing L with
  | nil => exact mass_start hr L
  | cons a q ih =>
    obtain ⟨i,R⟩ := a
    rw [List.map_cons] at hd hz
    have hi : L i = 0 := hz _ (.head _)
    have hc : Continuous (fun x : ℝ =>
        x * boxIntegral (boundaryValue g n) q (update L i x)) :=
      continuous_id.mul ((box_cont
        (show Continuous (boundaryValue g n) by unfold boundaryValue; fun_prop)
        q).comp ((cont_update i).comp (continuous_const.prodMk continuous_id)))
    let f : ℝ → State g n → ℝ := fun x B =>
      (B.up i ε 0).mass L - (B.up i ε (x ^ 2 / 2)).mass L
    have hf (x : ℝ) :
        HasDerivAt (fun y => Transfer.iterate hr ε q (f y))
          (x * boxIntegral (boundaryValue g n) q (update L i x)) x := by
      rw [← ih (List.nodup_cons.mp hd).2 _ (Graft.update_zero (q := q) hd hz x)]
      exact iter_deriv hr ε q f _ x (fun B => B.gain L i hi ε x)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hf x) (hc.intervalIntegrable 0 R)
    have hf₀ : f 0 = fun _ => 0 := by
      funext B
      simp [f]
    rw [hf₀,iter_zero,sub_zero] at he
    exact he.symm

theorem compact_box (q : List (Fin n × ℝ)) (hd : (q.map Prod.fst).Nodup) :
    boxIntegral (boundaryValue g n) q 0 =
      Transfer.iterate hr ε q (fun B => B.mass 0) :=
  (ordered hr ε q hd 0 (fun _ _ => rfl)).symm

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
