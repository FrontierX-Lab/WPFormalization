import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickPanel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickPointwise

/-! An integrable majorant indexed by two ordered marks and a puncture. -/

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


variable (E : Surface h R ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface h₃ C)
    {a b : Fin n} (ha : E (Surface.marked h a) = loc h₃ C false 0)
    (hb : E (Surface.marked h b) = loc h₃ C true 0)
    (D : Disk R.prestable.projection)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r)
    (ho : ∀ j, D.point z ≠ R.prestable.marks j)


namespace Cylinder

variable (S : Forget.Fibre.System (forget h) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
local notation "L" z:max => Diffeomorph.symm E (loc h₃ C false z)


open Moving.FibreIntegral
local notation "G" => flatRead C R E (Dₖ)

abbrev Labels (n : ℕ) := {ab : Fin n × Fin n // ab.1 ≠ ab.2} × Fin n

variable (j : Labels n)
local notation "J" => pair_chart C R h (Subtype.property (Prod.fst j))
local notation "U₁" => Classical.choose (J)
local notation "q" => Real.log ‖read h₃ C false ((U₁) (Surface.marked h (Prod.snd j)))‖

def envelope := panel C R (U₁) S k (q)


theorem envelope_int : Integrable (envelope C R S k j) :=
  (panel_int C R (U₁) (J).choose_spec.1 (J).choose_spec.2 S k (q)).1

theorem envelope_nonneg (u : ℂ) : 0 ≤ envelope C R S k j u :=
  panel_nonneg C R (U₁) S k (q) u

theorem envelope_sum :
    (∑ k, ∫ z, envelope C R S k j z) ≤ 8 * π :=
  panel_sum C R (U₁) (J).choose_spec.1 (J).choose_spec.2 S (q)

theorem family_int : Integrable (fun z => ∑ j, envelope C R S k j z) :=
  integrable_finsetSum _ (fun j _ => envelope_int C R S k j)

theorem family_sum :
    (∑ k, ∫ z, ∑ j, envelope C R S k j z) ≤ Fintype.card (Labels n) * (8 * π) := by
  simp_rw [integral_finsetSum _ (fun j _ => envelope_int C R S _ j)]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun j _ => envelope_sum C R S j).trans_eq (by simp)

omit [Smooth R.prestable.projection] in
theorem nonnegative (z : ℂ) : 0 ≤ Wₖ z := by
  by_cases hz : z ∈ tsupport (Wₖ)
  · have hw := S.weight_inner k hz
    rw [S.weight_at k k hw]
    exact div_nonneg ((Dₖ).cutoff_nonneg _)
      (S.total_pos ((Dₖ).ground_eq
        (ball_subset_closedBall (ball_subset_ball (Dₖ).small_lt.le hw)))).le
  exact le_of_eq (image_eq_zero_of_notMem_tsupport hz).symm

end Cylinder

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
