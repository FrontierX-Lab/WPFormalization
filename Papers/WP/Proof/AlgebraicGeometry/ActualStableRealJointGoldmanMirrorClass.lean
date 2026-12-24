import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorAxis

/-! Reflection descends continuously to the actual PSL conjugacy quotient. -/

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

variable (e : MulAut (Deck G.val))
  (κ : BorderedWP.MarkedRepresentation P L → BorderedWP.MarkedRepresentation P L)
  (hκ : ∀ (r : BorderedWP.MarkedRepresentation P L) b,
    (κ r).val.hom b = reflectingPSL (r.val.hom (e b)))

include hκ in
theorem mirror_conjugate (r s : Raw) (h : RepresentationConjugate r.val s.val) :
    RepresentationConjugate (κ r).val (κ s).val := by
  obtain ⟨c,hc⟩ := h
  refine ⟨reflectingPSL c,fun b => ?_⟩
  rw [hκ,hκ,hc,map_mul,map_mul,map_inv]

def classReflection : X₀ → X₀ := Quot.map κ (mirror_conjugate e κ hκ)

theorem classReflection_mk (r : Raw) :
    classReflection e κ hκ (toMarkedClass r) = toMarkedClass (κ r) := rfl

include hκ in
theorem continuous_rawMirror : Continuous κ := by
  have hRaw : Continuous (fun r : FN.Representation G => fun d : Word => r.hom d) :=
    continuous_induced_dom
  have hCoords := hRaw.comp
    (continuous_subtype_val : Continuous (fun r : Raw => r.val))
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro d
  change Continuous (fun r : Raw => (κ r).val.hom d)
  simp only [hκ]
  exact continuous_reflectingPSL.comp ((continuous_apply (e d)).comp hCoords)

theorem continuous_classReflection : Continuous (classReflection e κ hκ) :=
  continuous_quot_map (f := κ)
    (r := fun r s : Raw => RepresentationConjugate r.val s.val)
    (r' := fun r s : Raw => RepresentationConjugate r.val s.val)
    (mirror_conjugate e κ hκ) (continuous_rawMirror e κ hκ)

include hκ in
theorem classReflection_lift (hu : Regular u x) :
    Regular (κ ∘ u) x :=
  mirror_regular (u := u) (u' := κ ∘ u) e (fun z b => hκ (u z) b) hu

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
