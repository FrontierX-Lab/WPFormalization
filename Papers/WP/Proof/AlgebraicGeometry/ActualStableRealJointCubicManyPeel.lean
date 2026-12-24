import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyWeightMain
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapCompose

/-! Split the chosen coordinate off the full product before and after its derivative is removed. -/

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

open Sparse.Cubic.JointCap Sparse.Cubic.ManyCap
variable {m : ℕ} (u : Fin (m + 1) → Fin n) (L : ∀ j, MeasuredCut hr (u j) a)
    (σ : Fin (m + 1) → Equiv.Perm (Fin (n + 1))) (r : Fin (m + 1) → ℕ)
local notation "mv" ρ:max => movedClosed (arrows hr) (StableReal.atlas hr₁) hr₁ ρ 2

theorem many_peel (hL : ∀ j, ActualReflection hr₁ (L j).J)
    {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) (j : Fin (m + 1))
    (hj : σ j = Equiv.refl _) (i : I₁) (y : V) :
    let G := (L j).manyWeight (u ∘ j.succAbove) (fun b => L (j.succAbove b))
      (σ ∘ j.succAbove) (hL j) (fun b => hL (j.succAbove b)) (r ∘ j.succAbove) hs hu
    ((L j).manyWeight u L σ (hL j) hL r hs hu).value i y =
      G.value i y * iteratedDeriv (r j) (rise s) ((L j).moment i y) := by
  intro G
  rw [many_value,Fin.prod_univ_succAbove _ j,mul_comm,hj]
  rfl

theorem many_peel_zero (hL : ∀ j, ActualReflection hr₁ (L j).J)
    {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) (j : Fin (m + 1))
    (hj : σ j = Equiv.refl _) (i : I₁) (y : V) :
    let G := (L j).manyWeight (u ∘ j.succAbove) (fun b => L (j.succAbove b))
      (σ ∘ j.succAbove) (hL j) (fun b => hL (j.succAbove b)) (r ∘ j.succAbove) hs hu
    ((L j).manyWeight u L σ (hL j) hL (Function.update r j 0) hs hu).value i y =
      G.value i y * iteratedDeriv 0 (rise s) ((L j).moment i y) := by
  have he : (Function.update r j 0) ∘ j.succAbove = r ∘ j.succAbove := by
    funext b
    exact Function.update_of_ne (Fin.succAbove_ne j b) _ _
  have h := many_peel u L σ (Function.update r j 0) hL hs hu j hj i y
  dsimp only at h
  rw [he,Function.update_self] at h
  exact h

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
