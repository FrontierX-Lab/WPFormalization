import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWidthDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNCanonicalHeight

/-! A uniform upper bound on all chart pieces at each bounded height. -/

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


open ContinuousAlternatingMap
namespace Boundary


open Pieces Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves Physical.Liouville
open scoped Real

variable {hr} {i : Index (families hr)} {x : RealModel (WP.dimension g n)}
  {N : Scalar hr 0}
local notation "V" => RealModel (WP.dimension g n)
local notation "d₀" => WP.dimension g n
local notation "J" => SmoothCurves.rotation d₀

open Surgery

variable {κ : Type} [Fintype κ]

theorem layer_bound (H : Height hr) (w : Cutoff (domains hr))
    (R : V → ℝ) (hR : ∀ x ∈ smoothPart hr w, ∃ C, ∀ᶠ y in 𝓝 x,
      y ∈ smoothPart hr w → R y ≤ C) (t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ smoothPart hr w, H.value w.target x ≤ t → R x ≤ B := by
  classical
  have hi (p : w.realSupport) : ∃ B : ℝ, ∀ᶠ y in 𝓝 p.val,
      y ∈ smoothPart hr w → H.value w.target y ≤ t → R y ≤ B := by
    by_cases hs : p.val ∈ smoothOpen hr w.target
    · obtain ⟨B, hB⟩ := hR p.val ⟨p.property, hs⟩
      exact ⟨B, hB.mono fun y hy hy' _ => hy hy'⟩
    refine ⟨0, ?_⟩
    filter_upwards [H.diverges w.target p.val (w.inside p.property) hs (t + 1)]
      with y hy hy' h
    exact False.elim (not_le_of_gt (lt_add_one t) ((hy hy'.2).trans h))
  choose b hb using hi
  obtain ⟨s, hs⟩ := w.compactReal.elim_nhds_subcover' _ fun x hx => hb ⟨x, hx⟩
  refine ⟨∑ p ∈ s, |b p|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro x hx ht
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hs hx.1)
  obtain ⟨hp, hpx⟩ := mem_iUnion.mp hp
  exact (hpx hx ht).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun p => |b p|) (fun _ _ => abs_nonneg _) hp))

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
