import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreNormalized
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPoincare

/-! Pointwise existence and the actual norm read from any smooth branch. -/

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

open Surface
variable (U : Surface.UniformizesCurves hr)
local notation "Q₁" => domains hr₁
local notation "Y₁" i:max z:max => Pieces.curve (Q₁) i z


open Physical.Liouville

def DevelopsAt (i : J₁) (z : Model d₁) (b : ℂ → ℂ) : Prop :=
  ∃ (_ : Smooth (Y₁ i z).prestable.projection) (V' : UniformizesCurves hr),
    NormalizedBranch hr V' (F := Y₁ i z)
      (fibreFrame ((Q₁ i).coordinates.point z) ((Q₁ i).frames 0)) b

include U in
theorem develops_exists (i : J₁) {z : Model d₁} (hz : z ∈ valid hr₁ i) :
    ∃ b, DevelopsAt hr i z b := by
  have h := hz.2
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  obtain ⟨b,hb⟩ := normalized_exists hr U (F := Y₁ i z)
    (fibreFrame ((Q₁ i).coordinates.point z) ((Q₁ i).frames 0))
  exact ⟨b, h, U, hb⟩

theorem develops_value (i : J₁) (z : Model d₁) (b : Model d₁ × ℂ → ℂ)
    (hb : ContDiffAt ℝ ∞ b (z, 0)) (h : DevelopsAt hr i z (fun w => b (z, w))) :
    RegularMap b (z, 0) ∧ hyperbolicSquare hr U i z = 1 / (2 * Real.exp (poincareLog b (z, 0)))
      := by
  obtain ⟨hs, V', h'⟩ := h
  have hp : 0 < (b (z, 0)).im := by
    obtain ⟨_, _, _, _, _, _, _, _, hv⟩ := h'
    obtain ⟨u, hu, _⟩ := hv.self_of_nhds
    change (u : ℂ) = b (z, 0) at hu
    rw [← hu]
    exact u.im_pos
  have hm : RegularMap b (z, 0) := ⟨hb, hp, h'.1.differentiableAt, h'.2.1⟩
  rw [square_read]
  exact ⟨hm, normalized_weight hr V' U _ h' hm.pull⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
