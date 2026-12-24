import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRechart

/-! A nonsingular Jacobian of finitely many lengths implies local openness. -/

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


theorem rank_factor {f k l : V → V}
    (hf : Function.Injective (fderiv ℝ f x)) (hk : ContDiffAt ℝ 1 k x)
    (hl : ContDiffAt ℝ 1 l (k x)) (he : f =ᶠ[𝓝 x] l ∘ k) :
    Function.Injective (fderiv ℝ k x) := by
  rw [he.fderiv_eq,fderiv_comp x (hl.differentiableAt one_ne_zero)
    (hk.differentiableAt one_ne_zero)] at hf
  intro u v h
  apply hf
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h]

theorem open_factor {Y : Type} [TopologicalSpace Y] {v : V → Y}
    {a : Y → V} {b : V → Y} (hv : ContinuousAt v x) (ha : ContinuousAt a (v x))
    (he : b ∘ a =ᶠ[𝓝 (v x)] id) (hd : ContDiffAt ℝ 1 (a ∘ v) x)
    (hi : Function.Injective (fderiv ℝ (a ∘ v) x)) :
    𝓝 (v x) ≤ Filter.map v (𝓝 x) := by
  obtain ⟨k,hk,h₁,h₂⟩ := local_inverse_rank hd hi
  have ht : Tendsto k (𝓝 ((a ∘ v) x)) (𝓝 x) := by
    simpa only [h₁.self_of_nhds] using hk.continuousAt.tendsto
  have ht' := ht.comp ha.tendsto
  have h : v ∘ k ∘ a =ᶠ[𝓝 (v x)] id := by
    filter_upwards [ha.eventually h₂, he, ht'.eventually (hv.eventually he)]
      with q hq heq he'
    exact he'.symm.trans ((congrArg b hq).trans heq)
  have hm := show Filter.map v _ ≤ Filter.map v _ from Filter.map_mono ht'
  rwa [Filter.map_map,Filter.map_congr h,Filter.map_id] at hm

include F in
theorem open_of_test (hd : 0 < d₀) (hu : Regular u x) (h : TestCurves D u x) :
    𝓝 (toMarkedClass (u x)) ≤ Filter.map (Z₀) (𝓝 x) := by
  obtain ⟨r,hs,he,hr⟩ := waist_section F hu h
  have hv := (represented_raw hu).continuous
  have hq := undo_rechart F hr
  have hk := smooth_rechart F hd hu hs he hr
  apply open_factor hv (continuous_rechart F hu hs he) hq hk
  obtain ⟨a,_,ha,hi⟩ := h
  have hh := regular_reassembly F hs he hu
  refine rank_factor (f := lengths u a) (l := samples a ∘ reassemble F u r) hi hk ?_ ?_
  · apply samples_smooth hh
    intro j
    have he' : reassemble F u r (rechart F u r (toMarkedClass (u x))) =
        toMarkedClass (u x) := hq.self_of_nhds
    rw [he']
    exact ha j
  filter_upwards [hv.eventually hq] with z hz
  exact congrArg (samples a) hz.symm


def TestedFamily (hr : 2 < 2 * g + n) (D : ReferencePants G P g)
    (J : Identification g C) (W : Index (families hr) → Model d₀ → ℝ) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ u : V → Raw, ∀ᶠ z in 𝓝 y,
    ∃ h : Smooth ((domains hr).curve i (complexify _ z)).prestable.projection,
      J.proj ((domains hr).curve i (complexify _ z)) h =
        forgetMarking P L (toMarkedClass (u z)) ∧
      Regular u z ∧ TestCurves D u z ∧ SurfaceData D C u z (Real.log ∘ W i)

include F in
theorem family_of_test {W : Index (families hr) → Model d₀ → ℝ} {J : Identification g C}
    (hd : 0 < d₀) (h : TestedFamily hr D J W) : FamilyData hr D J W := by
  intro i y hy
  obtain ⟨v,hv⟩ := h i y hy
  refine ⟨v,?_⟩
  filter_upwards [hv] with z hz
  obtain ⟨q,hq,hu,ht,hs⟩ := hz
  exact ⟨q,hq,open_of_test F hd hu ht,hu,lengthChart_of_test hu ht,hs⟩

def TestedComparison (hr : 2 < 2 * g + n) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P (fun _ => 0) M
  ∃ (W : Index (families hr) → Model d₀ → ℝ) (J : Identification g C),
    DeterminantNorm hr W ∧ TestedFamily hr (actualWPPants g n hr) J W ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i → SupportBounds hr i p (W i)

theorem support_of_test (hd : 0 < d₀) (h : TestedComparison hr) : SupportComparison hr := by
  obtain ⟨W,J,hn,hf,hb⟩ := h
  let F := actualWPStableFN g n hr (fun _ => 0) (fun _ => le_rfl)
  exact ⟨W,J,hn,family_of_test F hd hf,hb⟩

theorem goldman_of_test (hd : 0 < d₀) (h : TestedComparison hr) :
    GoldmanComparison hr (fun _ => 0) := goldman_of_support (support_of_test hd h)

theorem positive_test
    (closed : ∀ (g : ℕ) (hs : WP.Stable g 0),
      0 < WP.dimension g 0 → TestedComparison hs)
    (marked : ∀ (g n : ℕ) (L : Fin (n + 1) → ℝ) (hs : WP.Stable g (n + 1)),
      (∀ i, 0 ≤ L i) → 0 < WP.dimension g (n + 1) → GoldmanComparison hs L) :
    PositiveApproximation :=
  positive_support (fun g hs hd => support_of_test hd (closed g hs hd)) marked

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
