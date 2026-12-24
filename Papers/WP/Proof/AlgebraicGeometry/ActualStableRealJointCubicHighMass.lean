import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighSplit

/-! Retain an arbitrary scalar in the integrated Stokes error. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁
local notation "c₁" => complexify d₁
local notation "I₁" => Index (families hr₁)

local notation "P₁" => actualWPPeripheral g (n + 1) hr₁
local notation "D₁" => actualWPPants g (n + 1) hr₁
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₁" i:max z:max => Pieces.curve (domains hr₁) i (c₁ z)
attribute [local instance] finiteType
open Sparse
local notation "Y₀" => realDiagram (arrows hr)
local notation "J₀" => SmoothCurves.rotation d₁

open Physical.Weak Forget.Descent WP.External.TopPairing
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y

theorem high_mass_gap {m v : ℕ} (a : ℝ) (f d q : Fin m → RealModel v → ℝ)
    (hf : ∀ l, Integrable (f l)) (hd : ∀ l, Integrable (d l)) (hq : ∀ l, Integrable (q l)) :
    ‖(∑ l, ∫ y, d l y) + a * ∑ l, ∫ y, q l y‖ ≤
      ‖∑ l, ∫ y, f l y‖ + ‖∑ l, ∫ y, f l y - (d l y + a * q l y)‖ := by
  have he (l : Fin m) : (∫ y, f l y - (d l y + a * q l y)) =
      (∫ y, f l y) - ((∫ y, d l y) + a * ∫ y, q l y) := by
    have h := (hq l).const_mul a
    have h' : Integrable (fun y => d l y + a * q l y) := (hd l).add h
    rw [integral_sub (hf l) h',integral_add (hd l) h,integral_const_mul]
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  generalize (∑ l, ∫ y, f l y) = x
  generalize (∑ l, ∫ y, d l y) + a * ∑ l, ∫ y, q l y = z
  simpa only [sub_sub_cancel] using norm_sub_le x (x - z)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
