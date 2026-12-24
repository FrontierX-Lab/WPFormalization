import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMixedWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDensityShrink

/-! Cross weights transfer to the diagonal weights of both disk systems. -/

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


variable (S T : System F C) (i : Fin S.size) (j : Fin T.size)
local notation "D" => System.disk S i
local notation "E" => System.disk T j

theorem external_change {z : ℂ} (h : z ∈ (D).small.overlap (E).small) :
    T.externalWeight D j z = T.weight j j ((D).small.transfer (E).small z) ∧
    S.weight i i z = S.externalWeight E i ((D).small.transfer (E).small z) := by
  obtain ⟨ht,he⟩ := (D).small.moves (E).small h
  change (D).point z = (E).point _ at he
  rw [T.external_at D j h.1,S.weight_at i i h.1,T.weight_at j j ht,S.external_at E i ht,he]
  exact ⟨rfl,rfl⟩

theorem external_inner {z : ℂ} (hw : S.weight i i z ≠ 0) :
    z ∈ ball (0 : ℂ) (D).small.r :=
  S.weight_inner i (subset_tsupport _ hw)

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
