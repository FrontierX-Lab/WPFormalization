import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleStrictCap

/-! Descend the correction to the actual moduli space and retain the frame jump for every label. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP



variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


open Origin Observation
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}
    {θ : RealModel (WP.dimension g n) → Fin (pantsDimension g n) → ℝ}


local notation "U₀" => complexAtlas hr
local notation "M₀" => BorderedWP.Moduli P L

open scoped Classical in
def correction (hr : 2 < 2 * g + n) (J : Identification g C) (H : M₀ → ℝ)
    (i : Index (families hr)) (x : V) :=
  if h : x ∈ smoothOpen hr i then H (J.proj ((domains hr).curve i (c₀ x)) h.2) else 0

theorem change_real_correction (J : Identification g C) (H : M₀ → ℝ)
    (a : (charts hr).A) (hx : x ∈ (charts hr).C.overlap a)
    (hs : x ∈ smoothOpen hr ((charts hr).C.source a)) :
    correction hr J H ((charts hr).C.source a) x =
      correction hr J H ((charts hr).C.target a) ((charts hr).C.arrow a x) := by
  have ht := (smooth_arrow hr a hx).mp hs
  let y : (charts hr).C.chart ((charts hr).C.source a) := ⟨x,(charts hr).C.overlapSub a hx⟩
  let z : (charts hr).C.chart ((charts hr).C.target a) :=
    ⟨(charts hr).C.arrow a x,(charts hr).C.mapsTo a hx⟩
  have he := ((charts hr).comparison _ _ y z).mpr ⟨a,rfl,rfl,hx,rfl⟩
  rw [correction,correction,dite_eq_left hs,dite_eq_left ht]
  exact congrArg H ((J.classify _ _ hs.2 ht.2).mpr he)

theorem change_correction (J : Identification g C) (H : M₀ → ℝ)
    (a : Arrow (comparisons hr)) {z : Model d₀} (hz : z ∈ (U₀).overlap a) :
    correction hr J H ((U₀).source a) ((c₀).symm z) =
      correction hr J H ((U₀).target a) ((c₀).symm ((U₀).arrow a z)) := by
  let y := (c₀).symm z
  have he : c₀ y = z := (c₀).apply_symm_apply z
  have h₁ : y ∈ (charts hr).C.overlap a := by
    change c₀ y ∈ (diagram (comparisons hr)).overlap a
    rw [he]
    exact hz.1
  have ht := change_real_correction J H a h₁ hz.2
  change _ = correction hr J H ((U₀).target a) ((c₀).symm ((U₀).arrow a (c₀ y))) at ht
  rw [he] at ht
  exact ht

def corrected (hr : 2 < 2 * g + n) (J : Identification g C) (H : M₀ → ℝ)
    (i : Index (families hr)) (x : V) :=
  (referenceMetrics hr).weight L i x + correction hr J H i x

theorem corrected_jump (J : Identification g C) (H : M₀ → ℝ)
    (a : Arrow (comparisons hr)) {z : Model d₀} (hz : z ∈ (U₀).overlap a) :
    corrected hr J H ((U₀).source a) ((c₀).symm z) =
      corrected hr J H ((U₀).target a) ((c₀).symm ((U₀).arrow a z)) +
        SmoothCurves.jump hr L a z := by
  rw [corrected,corrected,change_correction J H a hz,(referenceMetrics hr).transform hr L a z hz]
  abel

theorem corrected_chart (J : Identification g C) (H : M₀ → ℝ) (hx : x ∈ smoothOpen hr i)
    (h : J.proj ((domains hr).curve i (c₀ x)) hx.2 =
      forgetMarking P L (toMarkedClass (u x))) :
    corrected hr J H i x =
      (referenceMetrics hr).weight L i x + H (forgetMarking P L (toMarkedClass (u x))) := by
  rw [corrected,correction,dite_eq_left hx,h]

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
