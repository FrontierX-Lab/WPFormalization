import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPointedMirror
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorVertical

/-! Physical translation reflected along a reversed normalized cuff. -/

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

open WP.Geometry.HyperbolicModel.Axial Classification WP.Geometry.HyperbolicCollar
open WP.V5.Local.CoreMarking
open scoped UpperHalfPlane

theorem mirror_length (a : PSL2) :
    physicalLength (reflectingPSL a) = physicalLength a := by
  let E := verticalReflectIsometry
  have he (z : ℍ) : dist (E z) ((reflectingPSL a) • E z) = dist z (a • z) := by
    change dist (Filling.Developing.Mirror.vertical z)
      ((reflectingPSL a) • Filling.Developing.Mirror.vertical z) = _
    rw [← Filling.Developing.Mirror.vertical_action]
    exact E.dist_eq _ _
  apply congrArg sInf
  ext d
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨z,rfl⟩ := E.surjective u
    exact ⟨z,(he z).symm⟩
  rintro ⟨z,rfl⟩
  exact ⟨E z,he z⟩

theorem mirror_diagonal (t : ℝ) :
    reflectingPSL (proj (diagonal t)) = proj (diagonal t) := by
  rw [← mirror_proj]
  apply congrArg proj
  apply Subtype.ext
  change mirror (diagonal t).val = _
  rw [mirror_entries,diagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def reverseFrame (A : SL₂) := mirrorSL A * quarterTurn

theorem mirror_translation (A : SL₂) (t : ℝ) :
    physicalAxisTranslation (reverseFrame A) (-t) =
      reflectingPSL (physicalAxisTranslation A t) := by
  have h₁ : reverseFrame A * diagonal (-t) * (reverseFrame A)⁻¹ =
      mirrorSL A * diagonal t * (mirrorSL A)⁻¹ := by
    rw [reverseFrame,mul_inv_rev]
    rw [show diagonal t = quarterTurn * diagonal (-t) * quarterTurn⁻¹ by
      rw [quarterTurn_conjugate_diagonal, neg_neg]]
    group
  change proj _ = reflectingPSL (proj _)
  rw [h₁,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,
    map_mul,map_mul,map_inv,mirror_proj,mirror_diagonal]

theorem mirror_frame {ρ σ : FN.Representation G} {a : Word} {A : SL₂}
    (ha : NormalizesImageAxis ρ a A)
    (hb : σ.hom a = reflectingPSL ((ρ.hom a)⁻¹)) :
    NormalizesImageAxis σ a (reverseFrame A) := by
  have h : physicalLength (σ.hom a) = physicalLength (ρ.hom a) := by
    rw [hb,mirror_length,physicalLength_inv]
  refine ⟨h.symm ▸ ha.1,?_⟩
  rw [h,hb]
  have hh := ha.2
  conv_lhs => rw [hh]
  have ht (t : ℝ) : (physicalAxisTranslation A t)⁻¹ = physicalAxisTranslation A (-t) := by
    change (proj _)⁻¹ = proj _
    rw [← map_inv,mul_inv_rev,mul_inv_rev,inv_inv,diagonal_inv,mul_assoc]
  rw [ht, ← mirror_translation,neg_neg]

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
