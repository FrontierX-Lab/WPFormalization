import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTwistSurface
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPositivePolygon

/-! Boundary multiplicities on a cut detected by additive peripheral characters. -/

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

theorem cut_character_zero (R : Cut D j) (χ : Word → ℝ)
    (ha : ∀ a b, χ (a * b) = χ a + χ b) : ((ends R).map χ).sum = 0 := by
  have h : diff χ = fun _ _ => 0 := by
    funext a b
    rw [diff, ha]
    ring
  have he := total_add (diff χ) (diff χ) R
  have he' : (fun a b => diff χ a b + diff χ a b) = diff χ := by simp [h]
  rw [he', total_diff] at he
  linarith

theorem cut_character_sum (R : Cut D j) (hp : ∀ a ∈ ends R, ForwardEnd P a)
    (hχ : ∀ t i : Fin n, ∃ χ : Word → ℝ, (∀ a b, χ (a * b) = χ a + χ b) ∧
      ∀ k, χ (P.generator k) = (if t = k then 1 else 0) - (if i = k then 1 else 0))
    (r : ConjClasses Word → ℝ) :
    n * ((endClasses R).map r).sum =
      (ends R).length * ∑ t, r (ConjClasses.mk (P.generator t)) := by
  choose χ ha hc using hχ
  let p (i : Fin n) := r (ConjClasses.mk (P.generator i))
  let f (a : Word) := ∑ i : Fin n, ∑ t : Fin n, p t * χ t i a
  have hf (a b : Word) : f (a * b) = f a + f b := by
    simp only [f, ha, mul_add, Finset.sum_add_distrib]
  have hh (a : Word) (he : a ∈ ends R) :
      f a = n * r (ConjClasses.mk a) - ∑ t, p t := by
    obtain ⟨k, hk⟩ := hp a he
    rw [← ConjClasses.mk_eq_mk_iff_isConj.mpr hk]
    have h₁ : f a = f (P.generator k) := by
      obtain ⟨b, rfl⟩ := isConj_iff.mp hk
      rw [hf,hf]
      have h₀ := hf b b⁻¹
      rw [mul_inv_cancel] at h₀
      have h₂ := hf 1 1
      rw [one_mul] at h₂
      linarith
    rw [h₁]
    change f (P.generator k) = n * p k - ∑ t, p t
    simp only [f,hc,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp
  have he := cut_character_zero R f hf
  simp only [List.map_congr_left hh, sub_eq_add_neg, List.sum_map_add] at he
  rw [list_mul] at he
  rw [endClasses, List.map_map]
  simpa only [Function.comp_def, p, List.map_const', List.sum_replicate,
    nsmul_eq_mul, mul_neg, neg_neg] using
    eq_neg_of_add_eq_zero_left he

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
