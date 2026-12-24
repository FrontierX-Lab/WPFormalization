import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedIntegralSheets
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedCutoffSaturation

/-! A cutoff that retains the whole stabilizer at its centre and excludes
all distinct points isomorphic to that centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
namespace Area

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}

theorem isolate (R : P.Pairs) {i : Index Y} {x : Model d}
    (hx : x ∈ (P i).coordinates.domain) :
    ∃ u : Cutoff P, u.weight x = 1 ∧ Nonempty (Branches R i u x) ∧
      ∀ a : Branches R i u x, a.val.1 = x := by
  obtain ⟨t, ht, _, htx⟩ := cutoff_at P i x ((P i).coordinates.isOpen.mem_nhds hx)
    Set.Subset.rfl
  have hi : t.support ⊆ (P i).coordinates.domain := ht ▸ t.inside
  let F := Fibre R i i x t.support
  let _ : Finite F := fibre_finite R hx t.compact hi
  let D := Set.range (fun a : F => a.val.1) \ {x}
  have hc : IsClosed D := (Set.finite_range (fun a : F => a.val.1)).sdiff.isClosed
  have he : Dᶜ ∈ 𝓝 x := hc.isOpen_compl.mem_nhds fun h => h.2 rfl
  have hsup : t.support ∈ 𝓝 x := by
    filter_upwards [t.smooth.continuous.continuousAt.eventually_ne
      (show t.weight x ≠ 0 by rw [htx]; exact one_ne_zero)] with y hy
    exact t.supported y hy
  obtain ⟨u, hu, hs, hux⟩ := cutoff_at P i x (inter_mem hsup he)
    (Set.Subset.trans Set.inter_subset_left hi)
  refine ⟨u, hux, ?_, ?_⟩
  · have hx' := u.supported x (by rw [hux]; exact one_ne_zero)
    change Nonempty (↥(Fibre R i u.target x u.support))
    rw [hu]
    exact ⟨toFibre R hx (hs.trans (Set.inter_subset_left.trans hi)) ⟨⟨x, hx'⟩, 𝟙 _⟩⟩
  · change ∀ a : Fibre R i u.target x u.support, a.val.1 = x
    rw [hu]
    intro a
    by_contra hn
    exact (hs a.property.1).2 ⟨⟨⟨a.val, (hs a.property.1).1, a.property.2⟩, rfl⟩, hn⟩

end Area
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
