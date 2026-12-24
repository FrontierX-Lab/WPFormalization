import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorShores

/-! Each reflected cuff admits its own deck representative in the true marking. -/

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

def CuffReversal (D : ReferencePants G P g) (e : MulAut (Deck G.val)) : Prop :=
  ∀ j, ∃ (b : Deck G.val) (T : ℍ ≃ₜ ℍ),
    let c := MulAut.conj b * e
    (∀ a : Word, ∀ z, T ((a : PSL2) • z) = (c a : PSL2) • T z) ∧
    c (D.axis j).deck = (D.axis j).deck⁻¹ ∧
    T '' componentRegion (D.axis j) (D.sides j).left =
      componentRegion (D.axis j) (D.sides j).left ∧
    T '' componentRegion (D.axis j) (D.sides j).right =
      componentRegion (D.axis j) (D.sides j).right

variable (e : MulAut (Deck G.val))
  (κ : BorderedWP.MarkedRepresentation P L → BorderedWP.MarkedRepresentation P L)
  (hκ : ∀ (r : BorderedWP.MarkedRepresentation P L) b,
    (κ r).val.hom b = reflectingPSL (r.val.hom (e b)))

def alignedMirror (b : Word) (r : Raw) : Raw :=
  markedFrickeConjugate (reflectingPSL (r.val.hom b)) (κ r)

include hκ in
theorem aligned_hom (b : Word) (r : Raw) (a : Word) :
    (alignedMirror κ b r).val.hom a =
      reflectingPSL (r.val.hom ((MulAut.conj b * e) a)) := by
  rw [alignedMirror,markedFrickeConjugate_hom,hκ]
  change _ = reflectingPSL (r.val.hom (b * e a * b⁻¹))
  rw [map_mul r.val.hom,map_mul r.val.hom,map_inv r.val.hom,map_mul,map_mul,map_inv]

theorem aligned_class (b : Word) (r : Raw) :
    toMarkedClass (alignedMirror κ b r) = classReflection e κ hκ (toMarkedClass r) :=
  toMarkedClass_markedFrickeConjugate _ _

include F in
theorem reflection_cuff (h : CuffReversal D e) (q : X₀) (j : Fin d₀) :
    cuff D j (classReflection e κ hκ q) = cuff D j q := by
  obtain ⟨b,_,_,ha,_,_⟩ := h j
  obtain ⟨r,rfl⟩ : ∃ r : Raw, toMarkedClass r = q := ⟨rep q,rep_class q⟩
  rw [← aligned_class e κ hκ b,← chart_length F,← chart_length F,F.actualLength,
    F.actualLength,aligned_hom e κ hκ,ha,map_inv r.val.hom,mirror_length,physicalLength_inv]

local notation "Λ" => Fin (WP.dimension g n) → ℝ

theorem reflection_move (h : CuffReversal D e) {q r : X₀} {t : ℝ} (hm : Moves D j q r t) :
    let m := classReflection e κ hκ
    (F.chart (m r)).val = ((F.chart (m q)).val.1,
      fun i => raw F (m q) i + if i = j then -t else 0) := by
  obtain ⟨b,T,hT,ha,hl,hr⟩ := h j
  obtain ⟨σ,hσ,rfl⟩ := hm
  have ht := mirror_shores T hT ha hl hr (aligned_hom e κ hκ b (rep q))
    (aligned_hom e κ hκ b σ) hσ
  have he := F.actualTwist _ _ _ _ ht
  rw [aligned_class e κ hκ,aligned_class e κ hκ,rep_class] at he
  exact he

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
