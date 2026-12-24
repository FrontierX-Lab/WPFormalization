import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMixedChange
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDensityShrink

/-! Match two central slices built using unrelated systems on the same marked curve. -/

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


open Pieces.Moving.FibreIntegral.Relative
variable (S T : System F C) (L : Density.Slice (Fin S.size)) (U : Density.Slice (Fin T.size))

local notation "D" i => System.disk S i
local notation "E" j => System.disk T j
local notation "δ" i:max j:max => Disk.change (Disk.small (D i)) (Disk.small (E j))

def match_slices
    (hl : ∀ i z, L.cover.wt i z = S.weight i i z)
    (hu : ∀ j z, U.cover.wt j z = T.weight j j z)
    (comp : ∀ i j z, z ∈ (δ i j).source →
      L.first i z = U.first j ((δ i j) z) ∧
      L.second i z = U.second j ((δ i j) z) ∧
      L.omega i z = |(fderiv ℝ (δ i j) z).det| * U.omega j ((δ i j) z)) :
    Density.Match L U where
  disk i j := {
    change := δ i j
    holomorphic := fun _ h => ((D i).small.transfer_analytic (E j).small h).differentiableAt
    left := T.externalWeight (D i) j
    right := S.externalWeight (E j) i
    cl := (T.external_smooth (D i) j).continuous
    cr := (S.external_smooth (E j) i).continuous
    from_left := fun _ hw h => T.external_in _ _ (S.external_inner i ((hl _ _) ▸ hw)) h
    from_right := fun _ hw h => S.external_in _ _ (T.external_inner j ((hu _ _) ▸ hw)) h
    read := by
      intro z hz
      rw [hl,hu]
      exact S.external_change T i j hz
    scalar := by
      intro z hw h
      have H := comp i j z (T.external_in _ _ (S.external_inner i ((hl _ _) ▸ hw)) h)
      exact ⟨H.1,H.2.1⟩
    form := fun z hw h =>
      (comp i j z (T.external_in _ _ (S.external_inner i ((hl _ _) ▸ hw)) h)).2.2 }
  source i z hw _ := T.external_sum (D i) z (S.external_inner i ((hl i z) ▸ hw))
  target j z hw _ := S.external_sum (E j) z (T.external_inner j ((hu j z) ▸ hw))

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
