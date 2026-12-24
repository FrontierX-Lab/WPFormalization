import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSurfaceFunctional

/-! The relative pairing descends through a change of frame and infinitesimal coboundaries. -/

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

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

local notation "Co" => (Deck G.val → Mat)

theorem relative_frame (R : Cut D j) {ρ σ : Raw} {a : PSL2}
    (ha : ∀ b, σ.val.hom b = a * ρ.val.hom b * a⁻¹)
    {U T U' T' Y X' Y' : Co} (hu : Cocycle ρ U) (ht : EndCondition ρ (ends R) T Y)
    (hu' : EndCondition σ (ends R) U' X') (hv' : EndCondition σ (ends R) T' Y')
    (hc : Cocycle σ T') {p q : Mat}
    (hp : U' = (act a ∘ U) + cob σ p) (hq : T' = (act a ∘ T) + cob σ q) :
    pairing R σ U' T' Y' = pairing R ρ U T Y := by
  have ha' (b : Word) (X : Mat) :
      act (σ.val.hom b) (act a X) = act a (act (ρ.val.hom b) X) := by
    rw [ha, ← act_mul, inv_mul_cancel_right, act_mul]
  have hu₀ : Cocycle σ (act a ∘ U) := by
    intro b c
    simp only [Function.comp_apply, hu b c, map_add, ha']
  let Z := fun b => act a (Y b) + q
  have hZ : EndCondition σ (ends R) T' Z := by
    intro b hb
    rw [hq, Pi.add_apply, Function.comp_apply, ht b hb]
    simp only [Z, cob, map_add, map_sub, ha']
    abel
  have he : penalty σ (ends R) U' Y' = penalty σ (ends R) U' Z := by
    apply congrArg List.sum
    apply List.map_congr_left
    exact fun b hb => primitive_independent _ _ _ _ _ _ _ (hu' b hb) (hv' b hb) (hZ b hb)
  have h₀ : pairing R σ U' T' Z = pairing R σ (act a ∘ U) T' Z := by
    change pairingLeft R σ T' Z U' = pairingLeft R σ T' Z (act a ∘ U)
    rw [hp,map_add,show pairingLeft R σ T' Z (cob σ p) = 0 from relative_null R hc hZ p,
      add_zero]
  have h₁ : cup σ (act a ∘ U) (act a ∘ T) = cup ρ U T := by
    funext b c
    simp only [cup, Function.comp_apply, ha', trace_act]
  have h₂ : penalty σ (ends R) (act a ∘ U) (act a ∘ Y) = penalty ρ (ends R) U Y := by
    simp only [penalty, primitive, Function.comp_apply, ha', trace_act]
  rw [pairing_total, he, ← pairing_total, h₀, hq]
  exact (relative_gauge R hu₀ (act a ∘ T) (act a ∘ Y) q).trans
    (by rw [pairing_total, pairing_total, h₁, h₂])

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
