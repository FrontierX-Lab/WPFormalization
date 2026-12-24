import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMassDilation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMassConvergence

/-! Extract the descendant recursion using only positive-length total masses. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

namespace MassIdentity

theorem rescaled (h : MassIdentity)
    (g : ℕ) (hg : 2 ≤ g) (x r : ℝ) (hr : 2 ≤ r) (L : List ℝ) (hl : L.length + 1 ≤ 3 * g - 3)
    (hx : 0 < x) (hp : ∀ t ∈ L, 0 < t) : sheet g r (x :: L) = pieces g r x L := by
  have hr' : 0 < r := by linarith
  have hL : ∀ t ∈ dilate r L, 0 < t := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact mul_pos hr' (hp s hs)
  have H := ordered_sewing.length g hg (r * x) (dilate r L)
    (by simpa [dilate] using hl) (mul_pos hr' hx) hL
  rw [rawPieces_dilate h g hg x r hr L (fun t ht => (hp t ht).le)] at H
  have E := (mass_dilate g (x :: L) r hr).symm.trans H
  exact mul_left_cancel₀ (pow_ne_zero _ hr'.ne') E

theorem leading (h : MassIdentity) :
    PositivePants := by
  intro g hg x L hl hx hp
  have hp' : ∀ t ∈ L, 0 ≤ t := fun t ht => (hp t ht).le
  exact tendsto_nhds_unique
    ((sheet_limit h g (x :: L) (by simp) (by simpa [hx.le] using hp')).congr'
      ((eventually_ge_atTop 2).mono fun r hr => rescaled h g hg x r hr L hl hx hp))
    (pieces_limit h g x L hx hp')

theorem sorted (h : MassIdentity) :
    SortedDVV :=
  (leading h).sorted


end MassIdentity

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
