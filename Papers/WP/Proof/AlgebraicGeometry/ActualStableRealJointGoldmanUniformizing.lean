import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTessellation

/-! Physical comparison from local uniformizing data and boundary control. -/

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


open scoped UpperHalfPlane

def Uniformizing (D : ReferencePants G P g) (C : InversePrecompositionAction P L M)
    (φ : S.Index → Model d₀ × ℂ → ℝ) (u : V → Raw) : Prop :=
  ∃ Z : V → ℂ → Mat,
    (∀ v, ContDiffOn ℝ ∞ (Z v) half ∧ Variation u x v half (deckMap (u x)) (Z v)) ∧
    (∀ p ∈ half, ∃ l q, 0 < wt S l (q p) ∧ Patch S φ Z l p q) ∧
    ∀ a : M.geometricAut, ∃ o : ℍ, ∀ j : Fin d₀, ∃ (R : Cut D j) (s : ℝ),
      s * s = 1 ∧ ends R = [] ∧ Tessellation S φ R s (moved C a u x) o Z

def UniformizingLaw (hr : 2 < 2 * g + n) (D : ReferencePants G P g)
    (J : Identification g C) (N : Scalar hr L) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ u : V → Raw, ∀ᶠ z in 𝓝 y,
    ∃ h : Smooth ((domains hr).curve i (complexify _ z)).prestable.projection,
      J.proj ((domains hr).curve i (complexify _ z)) h =
        forgetMarking P L (toMarkedClass (u z)) ∧
      𝓝 (toMarkedClass (u z)) ≤ Filter.map (BorderedWP.toMarkedClass ∘ u) (𝓝 z) ∧
      Regular u z ∧ LengthChart u z ∧
      ∃ (S : Relative.Symbol (Physical.Liouville.weight N i) (c₀ z))
        (φ : S.Index → Model d₀ × ℂ → ℝ),
          (letI := S.finite; Hyperbolic S.curvature φ) ∧
          (∀ l p, 0 ≤ wt S l p) ∧ Uniformizing S D C φ u

theorem frame_law_of_uniformizing {J : Identification g C}
    (h : UniformizingLaw hr D J N) : FrameLaw hr D J N := by
  apply frame_law_of_lengths
  intro l y hy
  obtain ⟨v,hv⟩ := h l y hy
  refine ⟨v,?_⟩
  filter_upwards [hv] with z hz
  obtain ⟨q,hq,ho,hv,hl,S,φ,he,hw,Z,hZ,hp,ht⟩ := hz
  refine ⟨q,hq,ho,hv,hl,S,φ,he,hw,patch_develops S hZ hp,fun a => ?_⟩
  obtain ⟨o,ha⟩ := ht a
  exact all_markings S a hZ ha

variable (hr)

def UniformizingComparison (L : Fin n → ℝ) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  ∃ (J : Identification g C) (N : Scalar hr L),
    UniformizingLaw hr (actualWPPants g n hr) J N ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i → N.Controlled i p

theorem goldman_of_uniformizing {L : Fin n → ℝ} (h : UniformizingComparison hr L) :
    GoldmanComparison hr L := by
  obtain ⟨J,N,hc,hb⟩ := h
  exact goldman_of_frames hr ⟨J,N,frame_law_of_uniformizing hc,hb⟩

theorem positive_uniformizing
    (closed : ∀ (g : ℕ) (hs : WP.Stable g 0),
      0 < WP.dimension g 0 → UniformizingComparison hs (fun _ => 0))
    (marked : ∀ (g n : ℕ) (L : Fin (n + 1) → ℝ) (hs : WP.Stable g (n + 1)),
      (∀ i, 0 ≤ L i) → 0 < WP.dimension g (n + 1) → GoldmanComparison hs L) :
    PositiveApproximation := by
  apply positive_goldman
  intro g n L hs hL hd
  cases n with
  | zero =>
    have he : L = fun _ => 0 := funext (fun i => Fin.elim0 i)
    rw [he]
    exact goldman_of_uniformizing hs (closed g hs hd)
  | succ n => exact marked g n L hs hL hd

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
