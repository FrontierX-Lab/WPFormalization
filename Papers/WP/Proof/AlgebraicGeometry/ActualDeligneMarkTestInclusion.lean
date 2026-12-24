import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkTestPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierAffineRefinementInsideOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualLogarithmicInclusionCoefficient

/-! The actual inclusion coefficient itself cuts out the full marking ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.MarkTest


open WP.Geometry.Prestable
local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {R : Type} [CommRing R] {g n : ℕ}
    (G : StableMarkedCurveFamily (pt R) g n)
local notation "C" => G.prestable.curve
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase G
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase G
local notation "inc" => actualStableMarkedLogarithmicTwist_inclusion G K

def inclusion (U : (C).affineOpens)
    (m : Γ(K, U.val) ≃ₗ[Γ(C, U.val)] Γ(C, U.val))
    (l : Γ(L, U.val) ≃ₗ[Γ(C, U.val)] Γ(C, U.val)) : Γ(C, U.val) :=
  l ((inc).app U.val (m.symm 1))

def Cuts (U : (C).affineOpens) : Prop :=
  ∀ (m : Γ(K, U.val) ≃ₗ[Γ(C, U.val)] Γ(C, U.val))
    (l : Γ(L, U.val) ≃ₗ[Γ(C, U.val)] Γ(C, U.val)),
      (actualStableMarkingDivisorIdeal G).ideal U = Ideal.span {inclusion G U m l}

theorem exists_cut {x : C} {W : (C).Opens} (hx : x ∈ W) :
    ∃ U : (C).affineOpens, x ∈ U.val ∧ U.val ≤ W ∧ Cuts G U := by
  obtain ⟨U, t, hu, hw, he, hr⟩ :=
    exists_actualCartierAffineRefinementInsideOpen (actualStableMarkingDivisorIdeal G)
      (actualStableMarkingDivisorIdeal_effectiveCartier_over_any_base G) hx
  refine ⟨U, hu, hw, ?_⟩
  intro m l
  obtain ⟨u, h, hv⟩ := actualLogarithmicInclusion_coefficient G U t he
    (isRightRegular_iff_mem_nonZeroDivisorsRight.mp hr.2) K m l
  have hc : inclusion G U m l = u * (t * m (m.symm 1)) := hv _
  rw [he, hc, LinearEquiv.apply_symm_apply, mul_one]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    simpa only [one_mul] using mul_dvd_mul_right (h.dvd : u ∣ 1) t
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_left _ _

variable {A : Type} [CommRing A] [IsLocalRing A] [G.prestable.curve.IsSeparated]

theorem cut_test (a : pt A ⟶ C) [QuasiCompact a] (U : (C).affineOpens)
    (ha : ⊤ ≤ a ⁻¹ᵁ U.val) (h : Cuts G U)
    (m : Γ(K, U.val) ≃ₗ[Γ(C, U.val)] Γ(C, U.val))
    (l : Γ(L, U.val) ≃ₗ[Γ(C, U.val)] Γ(C, U.val)) :
    actualMarkedOpenEvaluation a U.val ha (inclusion G U m l) = 0 ↔
      ∃ i, a = (a ≫ G.prestable.projection) ≫ G.prestable.marks i :=
  test G a U ha _ (h m l)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.MarkTest
