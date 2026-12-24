import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskCover

/-! The same normalized weights can be read on the curve or inside a disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace System

variable (S : System F C) (i j : Fin S.size)


def portion (s : Point C.prestable.curve) := (S.disk i).cutoff s / S.total s

theorem portion_sum (s : Point C.prestable.curve) (hs : s ≫ C.prestable.projection = 𝟙 _) :
    ∑ l, S.portion l s = 1 := by
  unfold portion
  rw [← Finset.sum_div]
  exact div_self (S.total_pos hs).ne'

theorem portion_nonneg (s : Point C.prestable.curve) : 0 ≤ S.portion i s :=
  div_nonneg ((S.disk i).cutoff_nonneg s)
    (Finset.sum_nonneg fun l _ => (S.disk l).cutoff_nonneg s)

theorem portion_at {v : ℂ} (hv : v ∈ ball 0 (S.disk i).small.r) :
    S.portion i ((S.disk i).point v) = S.cover.weight i i v :=
  (S.weight_at i i hv).symm

theorem portion_support {s : Point C.prestable.curve} (h : S.portion i s ≠ 0) :
    ∃ v ∈ ball 0 (S.disk i).small.r, (S.disk i).point v = s := by
  have he : (S.disk i).cutoff s ≠ 0 := by
    intro ht
    exact h (by rw [portion,ht,zero_div])
  obtain ⟨z,hz,h₀⟩ := (S.disk i).cutoff_support he
  exact ⟨z,(S.disk i).half_small hz,h₀⟩

end System


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
