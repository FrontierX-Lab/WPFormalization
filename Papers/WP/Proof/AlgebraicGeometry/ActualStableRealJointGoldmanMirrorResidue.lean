import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorInverse

/-! Transport of the Goldman cup product and orientation of the cusp correction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.ScreenedFiniteCap WPSource

namespace Physical.Holonomy.Goldman.Periods.Reflection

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
local notation "SL₂" => SL(2, ℝ)
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u
local notation "Z₁" => BorderedWP.toMarkedClass ∘ u'
local notation "J₀" => UpperHalfPlane.J

variable (e : MulAut (Deck G.val))
  (h : ∀ z a, (u' z).val.hom a = reflectingPSL ((u z).val.hom (e a)))

include h

theorem mirror_cup (hu : Regular u x) {v w : V} {z : Word → ℝ}
    (hz : cup (u x) (velocity hu v) (velocity hu w) = diff z) :
    cup (u' x) (velocity (mirror_regular e h hu) v) (velocity (mirror_regular e h hu) w) =
      diff (z ∘ e) := by
  funext a b
  rw [cup, mirror_velocity e h hu, mirror_velocity e h hu, h,
    mirror_act, mirror_trace]
  change cup (u x) (velocity hu v) (velocity hu w) (e a) (e b) = _
  rw [hz, diff, diff, Function.comp_apply, Function.comp_apply, Function.comp_apply, map_mul]

theorem mirror_cap (hu : Regular u x) (v : V) {b : Word} {X : Mat}
    (hx : velocity hu v (e b) = cob (u x) X (e b)) :
    velocity (mirror_regular e h hu) v b = cob (u' x) (mirror X) b := by
  rw [mirror_velocity e h hu, hx, cob, cob, h, mirror_act, map_sub]

theorem mirror_residue (hu : Regular u x) {v w : V} {z : Word → ℝ}
    (hz : cup (u x) (velocity hu v) (velocity hu w) = diff z) {b : Word}
    (hb : Peripheral P b) (he : IsConj b⁻¹ (e b)) :
    residue (u' x) (velocity (mirror_regular e h hu) v) (velocity (mirror_regular e h hu) w)
      (z ∘ e) (ConjClasses.mk b) =
      -residue (u x) (velocity hu v) (velocity hu w) z (ConjClasses.mk b) := by
  have hv := velocity_cocycle hu v
  have hw := velocity_cocycle hu w
  obtain ⟨X, hX⟩ := peripheral_velocity hu v hb
  obtain ⟨Y, hY⟩ := peripheral_velocity hu w hb
  obtain ⟨t, ht⟩ := isConj_iff.mp he
  have ht' : e b * t = t * b⁻¹ := by rw [← ht, inv_mul_cancel_right]
  have hx := cap_transport hv ht' (cap_inverse hv hX)
  have hy := cap_transport hw ht' (cap_inverse hw hY)
  let h' := mirror_regular e h hu
  rw [residue_value (velocity_cocycle h' v) (velocity_cocycle h' w)
      (mirror_cup e h hu hz) (mirror_cap e h hu v hx) (mirror_cap e h hu w hy),
    ← residue_inverse hv hw hz hX hY, ConjClasses.mk_eq_mk_iff_isConj.mpr he,
    residue_value hv hw hz hx hy, primitive,
    mirror_velocity e h hu, h, mirror_act, mirror_trace]
  rfl

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
