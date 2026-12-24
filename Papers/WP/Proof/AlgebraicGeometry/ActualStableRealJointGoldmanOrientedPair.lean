import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPairBasis

/-! Orient both members of the torus free pair by their common reference axis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open FreeGroup (of)
open WP.V5.Local.BorderedSource

theorem peripheral_conj {x : Word} (h : Peripheral P x) (d : Word) :
    Peripheral P (d * x * d⁻¹) := by
  obtain ⟨i, d', ht | ht⟩ := h
  · exact ⟨i, d * d', Or.inl (by rw [ht]; group)⟩
  exact ⟨i, d * d', Or.inr (by rw [ht]; group)⟩

theorem peripheral_cusp {x : Word} (h : Peripheral P x) : IsParabolicPSL (x : PSL2) := by
  obtain ⟨i, d, ht | ht⟩ := h
  · exact (P.complete x).mpr ⟨i, d, 1, one_ne_zero, by simpa only [zpow_one] using ht⟩
  exact (P.complete x).mpr ⟨i, d, -1, by decide, by simpa only [zpow_neg_one] using ht⟩

theorem positive_second (a : PSLAxis G.val) {u v : Word}
    (h : Peripheral P (u⁻¹ * v)) (hu : IsConj a.deck u)
    (hv : pslConjugateOrInverse a.deck v) : IsConj a.deck v := by
  obtain ⟨t, ht⟩ := isConj_iff.mp hu
  obtain ⟨r, hr | hr⟩ := hv
  · exact isConj_iff.mpr ⟨r, hr.symm⟩
  have he := peripheral_conj h t⁻¹
  have hh : t⁻¹ * (u⁻¹ * v) * (t⁻¹)⁻¹ =
      a.deck⁻¹ * (t⁻¹ * r) * a.deck⁻¹ * (t⁻¹ * r)⁻¹ := by
    rw [← ht, hr]
    group
  rw [hh] at he
  exact (waist_no_reverse a _ (peripheral_cusp he)).elim

theorem oriented_basis (a : PSLAxis G.val) {H : Subgroup Word} (B : FreeGroup Bool ≃* H)
    (hp : Peripheral P (B (of true)).val)
    (h₁ : pslConjugateOrInverse a.deck (B (of false)).val)
    (h₂ : pslConjugateOrInverse a.deck (B (of false * of true)).val) :
    ∃ u v : H, freePair u v ∧ Peripheral P (u.val⁻¹ * v.val) ∧
      IsConj a.deck u.val ∧ IsConj a.deck v.val := by
  let u := B (of false)
  let v := B (of false * of true)
  have ht : Peripheral P (u.val⁻¹ * v.val) := by
    unfold u v
    rw [map_mul, Subgroup.coe_mul, inv_mul_cancel_left]
    exact hp
  obtain ⟨t, he | he⟩ := h₁
  · have hu : IsConj a.deck u.val := isConj_iff.mpr ⟨t, he.symm⟩
    exact ⟨u, v, pair_basis B, ht, hu, positive_second a ht hu h₂⟩
  have hu : IsConj a.deck u.val⁻¹ := isConj_iff.mpr ⟨t, by unfold u; rw [he]; group⟩
  have hv : pslConjugateOrInverse a.deck v.val⁻¹ := by
    obtain ⟨r, hr | hr⟩ := h₂
    · exact ⟨r, Or.inr (by unfold v; rw [hr]; group)⟩
    exact ⟨r, Or.inl (by unfold v; rw [hr]; group)⟩
  have hh : Peripheral P ((u.val⁻¹)⁻¹ * v.val⁻¹) := by
    have hx := peripheral_conj (peripheral_inverse ht) u.val
    rw [show u.val * (u.val⁻¹ * v.val)⁻¹ * u.val⁻¹ =
        (u.val⁻¹)⁻¹ * v.val⁻¹ by group] at hx
    exact hx
  exact ⟨u⁻¹, v⁻¹, pair_inverse (pair_basis B), hh, hu, positive_second a hh hu hv⟩

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
