import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneAnomaly

/-! A change of coordinates for densities continuous after multiplication by the cutoff. -/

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
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

open Moving.FibreIntegral.Relative.Density

variable {ι κ : Type} [Fintype ι] [Fintype κ] (U : Partition ι) (f : ι → ℂ → ℝ)

theorem compact_split (h : ∀ i, Continuous (fun z => U.wt i z * f i z)) (b : ι → κ → ℂ → ℝ)
    (hb : ∀ i j, Continuous (b i j))
    (hs : ∀ i z, U.wt i z ≠ 0 → f i z ≠ 0 → (∑ j, b i j z) = 1) :
    U.integral f = ∑ i, ∑ j, ∫ z, U.wt i z * f i z * b i j z := by
  apply Finset.sum_congr rfl
  intro i _
  have hi (j : κ) : Integrable (fun z => U.wt i z * f i z * b i j z) :=
    ((h i).mul (hb i j)).integrable_of_hasCompactSupport
      ((U.compact i).mul_right.mul_right)
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Finset.mul_sum]
  by_cases hw : U.wt i z = 0
  · simp [hw]
  by_cases hf : f i z = 0
  · simp [hf]
  rw [hs i z hw hf,mul_one]

theorem compact_transfer {U : Partition ι} {dst : Partition κ}
    {f : ι → ℂ → ℝ} {g : κ → ℂ → ℝ} (T : Transfer U dst f g)
    (hf : ∀ i, Continuous (fun z => U.wt i z * f i z))
    (hg : ∀ j, Continuous (fun z => dst.wt j z * g j z)) :
    U.integral f = dst.integral g := by
  rw [compact_split U f hf (fun i j => (T.coord i j).left) (fun i j => (T.coord i j).cl) T.source,
    compact_split dst g hg (fun j i => (T.coord i j).right) (fun j i => (T.coord i j).cr) T.target,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => (T.coord i j).pair

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
