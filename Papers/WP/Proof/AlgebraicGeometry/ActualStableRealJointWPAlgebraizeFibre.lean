import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeIsolated

/-! Finiteness of every fibre of a nonconstant map on a compact smooth curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {Y Z : Physical.Object g n} [Smooth Y.prestable.projection] [Smooth Z.prestable.projection]
    {f : Surface hr Y → Surface hr Z}
local notation "X" => Y.prestable.curve
local notation "T" => Z.prestable.curve
local notation "p" => Y.prestable.projection
local notation "q" => Z.prestable.projection
local notation "M" => Surface hr Y
local notation "N" => Surface hr Z

theorem fibres_finite (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f)
    (hn : ¬ ∃ z, ∀ x, f x = z) (z : N) : {x | f x = z}.Finite := by
  let _ := Surface.connected hr Y
  let B := {w | f w = z}
  have hc : IsClosed B := isClosed_eq hf.continuous continuous_const
  have hcl : IsClopen (interior B) := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),isOpen_interior⟩
    intro w hw
    by_cases h : w ∈ B
    · have e : f w = z := h
      rcases local_fibre hf w with hg|hg
      · exact (hw (mem_interior_iff_mem_nhds.mpr
          (hg.mono fun _ he => he.trans e))).elim
      filter_upwards [hg] with v hv hi
      have hh : f v = z := show v ∈ B from interior_subset hi
      exact hw ((hv (hh.trans e.symm)) ▸ hi)
    exact Filter.mem_of_superset (hc.isOpen_compl.mem_nhds h)
      (Set.compl_subset_compl.mpr interior_subset)
  apply hc.isCompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro w hw
  have e : f w = z := hw
  rcases local_fibre hf w with hg|hg
  · have h : w ∈ interior B := mem_interior_iff_mem_nhds.mpr
      (hg.mono fun _ he => he.trans e)
    exact (hn ⟨z,fun v => show v ∈ B from
      interior_subset (Set.eq_univ_iff_forall.mp (hcl.eq_univ ⟨w,h⟩) v)⟩).elim
  obtain ⟨u,hu,ho,h⟩ := mem_nhds_iff.mp hg
  refine ⟨u,ho,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨h,hw⟩)⟩
  rintro v ⟨hv,he⟩
  exact hu hv ((show f v = z from he).trans e.symm)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
