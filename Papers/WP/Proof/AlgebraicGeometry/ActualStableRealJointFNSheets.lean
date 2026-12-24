import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNTrace

/-! Computing the Jacobian sum by the actual isomorphisms of marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

variable {d : ℕ} {Q : Type} {p π : RealModel d → Q} {D : Set (RealModel d)}
local notation "E" => RealModel d

open Pieces
variable {H : Type} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}
  {v : RealModel d → ℝ}

def indices (T : H → Tiling D p π v) (x : E) (a : H) : Set ℕ :=
  {j | x ∈ ((T a).branch j).source}

abbrev Hits (T : H → Tiling D p π v) (x : E) := Σ a : H, ↥(indices T x a)

def read (T : H → Tiling D p π v) (x : E) (i : Hits T x) : E :=
  ((T i.1).branch i.2.val).lift x

theorem density_hits (T : H → Tiling D p π v) (x : E) (u : Cutoff P)
    (hw : ∀ a j, x ∈ ((T a).branch j).source →
      |(((T a).branch j).deriv x).det| * v (((T a).branch j).lift x) =
        u.realWeight (((T a).branch j).lift x)) :
    (∑' a, (T a).density x) = ∑' i : Hits T x, ENNReal.ofReal (u.realWeight (read T x i)) := by
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun a => ?_
  unfold read Tiling.density
  rw [tsum_subtype (indices T x a) (fun j =>
    ENNReal.ofReal (u.realWeight (((T a).branch j).lift x)))]
  refine tsum_congr fun j => ?_
  unfold Branch.jacobian
  by_cases h : x ∈ ((T a).branch j).source
  · rw [indicator_of_mem h, indicator_of_mem (show j ∈ indices T x a from h),
      ← ENNReal.ofReal_mul (abs_nonneg _), hw a j h]
  · rw [indicator_of_notMem h, indicator_of_notMem (show j ∉ indices T x a from h)]

theorem mass_sheets_nonneg (R : P.Pairs) (u : Cutoff P) {i : Index Y} {z : Model d}
    (hz : z ∈ (P i).coordinates.domain) : 0 ≤ mass R u i z := by
  let _ := fibre_finite R hz u.compact u.inside
  let _ := Fintype.ofFinite (Fibre R i u.target z u.support)
  rw [mass, trace, finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun _ _ => u.nonneg _

theorem density_sheets (R : P.Pairs) (T : H → Tiling D p π v) (x : E) (u : Cutoff P)
    {i : Index Y} {z : Model d} (hz : z ∈ (P i).coordinates.domain)
    (e : Hits T x ≃ P.Sheets i u.target z u.support)
    (he : ∀ a, complexify d (read T x a) = (e a).1.val)
    (hw : ∀ a j, x ∈ ((T a).branch j).source →
      |(((T a).branch j).deriv x).det| * v (((T a).branch j).lift x) =
        u.realWeight (((T a).branch j).lift x)) :
    (∑' a, (T a).density x) = ENNReal.ofReal (mass R u i z) := by
  let _ := fibre_finite R hz u.compact u.inside
  let _ := Finite.of_injective _ (sheetEquiv R hz u.inside).injective
  let _ := Fintype.ofFinite (P.Sheets i u.target z u.support)
  rw [density_hits T x u hw, mass_sheets R u hz, finsum_eq_sum_of_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun a _ => u.nonneg a.1.val),
    ← tsum_fintype (L := SummationFilter.unconditional _), ← e.tsum_eq]
  refine tsum_congr fun a => ?_
  simp only [Cutoff.realWeight, Function.comp_apply, he]

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
