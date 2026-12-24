import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProductAway
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskRatio

/-! Compatibility of products at a point of an overlap. -/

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


namespace Orders

open SignedDegree Deligne.Adjunction

attribute [local instance] separated

local notation "X" => C.prestable.curve

variable {j : C.prestable.curve}
    (B : SignedDegree.Differential (Deligne.Adjunction.atlas C) j)



open Pieces.Moving.Radial
variable [Smooth C.prestable.projection] (D : Patch F C)

local notation "Ω" => Deligne.Adjunction.atlas C
local notation "m" => System.mass (C := C) (location B) (amount B) (D.disk.point 0)

variable (E : Patch F C)
local notation "m'" => System.mass (C := C) (location B) (amount B) (E.disk.point 0)
variable {B D E} (G : Display B D) (H : Display B E)

theorem Display.rewrite_at {z t : ℂ} (hz : z ∈ ball 0 D.disk.r) (ht : t ∈ ball 0 E.disk.r)
    (he : D.disk.point z = E.disk.point t) (hs : ∀ a, D.disk.point z ≠ location B a)
    (c : ℂ) (hc : c * D.scalar G.index z * D.disk.ratio Ω G.index H.index z =
      E.scalar H.index t) :
    c * localSection G.u m z = localSection H.u m' t := by
  obtain ⟨hi,ha⟩ := G.away hz hs
  obtain ⟨_,hb⟩ := H.away ht (he ▸ hs)
  have hj : ⊤ ≤ D.disk.point z ⁻¹ᵁ ((Ω) H.index).originalOpen := by rw [he]; exact H.inside t ht
  rw [← ha,← hb,← hc,← D.disk.same_ratio Ω H.index j E.disk he,
    mul_assoc (c * D.scalar G.index z),D.disk.ratio_mul Ω G.index H.index j
      (G.inside z hz) hj hi,mul_assoc]

variable (S : System F C) (a b : Fin S.size)

omit [Smooth C.prestable.projection] in
theorem overlap_avoids (hs : ∀ i, (S.patch i).protects (location B))
    (hn : a ≠ b) {z : ℂ} (hz : z ∈ (S.cover.change a b).source) :
    ∀ u, (S.disk a).point z ≠ location B u := by
  obtain ⟨ha,hb,he⟩ := S.changes a b hz
  intro u hu
  have h₁ := hs a z (ball_subset_closedBall ha) u hu
  have h₂ := hs b _ (ball_subset_closedBall hb) u (he.symm.trans hu)
  apply hn
  apply S.distinct
  change (S.disk a).point 0 = (S.disk b).point 0
  exact (congrArg (S.disk a).point h₁.symm).trans
    (he.trans (congrArg (S.disk b).point h₂))

end Orders

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
