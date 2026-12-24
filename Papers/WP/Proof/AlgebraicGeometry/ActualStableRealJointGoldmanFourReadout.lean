import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFourRegular

/-! The four-puncture bounded class needs just one uniformizing ratio readout. -/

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

open SmoothCurves
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

local notation "P₀" => actualWPPeripheral g n hr
local notation "C₁" => actualBorderedInversePrecompositionAction (P₀) 0
  (actualGeometricMarkingGroup (P₀))
local notation "F₁" => actualWPStableFN g n hr 0 (fun _ => le_rfl)

open Leading.Fixed Leading.Fixed.Full

theorem ratio_smooth_parameters {f : V → ℝ} (hr : RatioReadout F f m x) (j : Fin d₀) :
    ContDiffAt ℝ 1 (cuff D j ∘ m) x ∧
      ContDiffAt ℝ 1 (fun z => raw F (m z) j) x := by
  obtain ⟨T, hT, he⟩ := calibrated_readout F hr
  obtain ⟨hl, ha⟩ := measurements_regular hT
  refine ⟨hl j, (contDiffAt_pi.mp ha j).congr_of_eventuallyEq ?_⟩
  exact he.mono fun _ hz => (congrFun hz j).symm

theorem four_ratio_regular {L : Fin 4 → ℝ} {D : fourSurface.Decomposition}
    (F : ClassicalFNCoordinates D L)
    {q : RealModel 1 → BorderedWP.MarkedClass fourSurface.P L}
    {f : RealModel 1 → ℝ} {p : RealModel 1} (h : RatioReadout (intrinsicFN F) f q p) :
    Regular ((leftProbe F (0 : Fin 1)).normalizedRep ∘ q) p := by
  obtain ⟨hl, ht⟩ := ratio_smooth_parameters (intrinsicFN F) h (0 : Fin 1)
  exact four_regular F (ratio_continuous _ h) hl ht

theorem uniformization_congr {Y : Physical.Object g n} [Smooth Y.prestable.projection]
    {r s : MarkedRepresentation (P₀) 0}
    (h : Surface.UniformizedBy hr Y r) (he : toMarkedClass s = toMarkedClass r) :
    Surface.UniformizedBy hr Y s := by
  have hc : toModuli r = toModuli s := congrArg (forgetMarking (P₀) 0) he.symm
  obtain ⟨k, hk⟩ := (Filling.actual_moduli_iff hr r s).mp hc
  obtain ⟨u, hu⟩ := h
  refine ⟨u.trans k, fun i => ?_⟩
  change k (u (Surface.marked hr i)) = _
  rw [hu, hk]

local notation "h₄" => Leading.Fixed.hs fourSurface
local notation "F₄" => actualWPStableFN 0 4 (h₄) 0 (fun _ => le_rfl)

theorem four_single_bounded {f : Index (families (h₄)) → RealModel 1 → ℝ}
    (hf : InvariantDifference (h₄) 0 f)
    (ha : ∀ i, ∀ y ∈ smoothOpen (h₄) i,
      ∃ r : RealModel 1 → MarkedRepresentation fourSurface.P 0,
        ∀ᶠ z in 𝓝 y, (∃ _ : Smooth ((domains (h₄)).curve i (complexify _ z)).prestable.projection,
          Surface.UniformizedBy (h₄) ((domains (h₄)).curve i (complexify _ z)) (r z)) ∧
            RatioReadout (intrinsicFN (F₄)) (f i) (toMarkedClass ∘ r) z)
    (hb : ∀ i, ∀ p ∈ (charts (h₄)).C.chart i, p ∉ smoothOpen (h₄) i →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen (h₄) i → ‖f i x‖ ≤ B) :
    HasCuffClass (h₄) (cohomologyData 0 4) := by
  refine four_bounded_cuff hf ?_ hb
  intro i y hy
  obtain ⟨r, hr'⟩ := ha i y hy
  let Q := leftProbe (F₄) (0 : Fin 1)
  let q := BorderedWP.toMarkedClass ∘ r
  let v := Q.normalizedRep ∘ q
  have he : BorderedWP.toMarkedClass ∘ v = q :=
    funext fun z => (Q.normalized (q z)).choose_spec.1
  refine ⟨v, ?_⟩
  filter_upwards [hr'] with z hz
  obtain ⟨hs, hu⟩ := hz.1
  refine ⟨four_ratio_regular (F₄) hz.2, ⟨hs, uniformization_congr hu (congrFun he z)⟩, ?_⟩
  rw [he]
  exact hz.2

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
