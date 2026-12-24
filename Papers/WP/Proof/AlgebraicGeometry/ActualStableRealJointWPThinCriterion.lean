import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinAmbient

/-! The original primitive boundary law is equivalent to sparse short-interval tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory

theorem small_physical (h : SmallCaps) : PhysicalTests := by
  intro g n hg hn L hL hp hs
  have hr : 2 < 2*g+n := by omega
  change 0 < (active L).card at hp
  change 2*n + (active L).card ≤ 3*g-3 at hs
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  let M := Function.update L i 0
  have hc := h g n hg i M (update_nonneg hL i le_rfl) (Function.update_self _ _ _) (by
    unfold M
    rw [active_update,Finset.card_erase_of_mem hi]
    omega)
  apply ray_recover hr hn L hL
  filter_upwards [hc] with t ht
  have he : (fun j => t * M j) = Function.update (fun j => t * L j) i 0 := by
    funext j
    by_cases hj : j = i
    · simp [M,hj]
    simp [M,hj]
  rw [he,cap_replace] at ht
  exact ⟨i,ht⟩

theorem fixed_of_primitive (h : Descendant.PrimitiveBoundary) : FixedCaps := by
  intro g n hg i L hL _ _
  rw [cap_axis_iff _ _ _ hL]
  exact fun x hx => measured_iff.mpr (primitive_iff.mp h) g n _ (by unfold Stable; omega)
    (update_nonneg hL i hx)

theorem small_iff : Descendant.PrimitiveBoundary ↔ SmallCaps :=
  ⟨fun h => fixed_small (fixed_of_primitive h),fun h => physical_iff.mpr (small_physical h)⟩

theorem fixed_iff : Descendant.PrimitiveBoundary ↔ FixedCaps :=
  ⟨fixed_of_primitive,fun h => small_iff.mpr (fixed_small h)⟩

theorem higher_small_iff : HigherBoundary ↔ SmallCaps :=
  actual_boundary_from_three.symm.trans small_iff

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
