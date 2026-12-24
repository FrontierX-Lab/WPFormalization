import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReturnTrace

/-! Reconstruct the cut torus holonomy from the left trinion probe. -/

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

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

local notation "SL₂" => SL(2, ℝ)
local notation "mD" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))
local notation "up" => ((0, 1, 0, 1) : Slot)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {l t : E → ℝ} {B : E → SL(2, ℝ)}

open WP.Geometry.HyperbolicCollar
open FreeGroup (of)

variable {K : Subgroup (Deck G.val)} (T : FreeGroup Bool ≃* K)
    {v : E → BorderedWP.MarkedRepresentation P L} {a r : Deck G.val}
local notation "aT" => Subtype.val (T (of false))
local notation "bT" => Subtype.val (T (of true))

theorem recover_return (ha : aT = a) (hb : Peripheral P (bT)) (hd : IsConj a (aT * bT))
    (hv : ContinuousAt v p) (hl : ContDiffAt ℝ 1 l p) (hle : 0 < l p)
    (he : ∀ z, (v z).val.hom a = proj (mD (l z)))
    (hr : r ∈ K) (hx : ¬Commute ((v p).val.hom a) ((v p).val.hom r))
    (hs : ContDiffAt ℝ 1 (fun z => Holonomy.test up ((v z).val.hom r)) p)
    (hp : 0 < Holonomy.test up ((v p).val.hom r)) : K ≤ smoothWords v p := by
  obtain ⟨V₀, hc, hV, ht⟩ := positive_lift_continuous hv hb
  let Γ := (v p).val.hom.range
  let _ : DiscreteTopology Γ := (v p).property.discrete
  have hn : V₀ p 0 1 ≠ 0 := by
    refine actual_discrete_axial_pair_upper_ne_zero Γ (l p) hle (V₀ p)
      ⟨a, he p⟩ ⟨bT, (hV p).symm⟩ ht ?_
    change ¬Commute (proj (mD (l p))) (proj (V₀ p))
    rw [← he, hV]
    exact probe_noncommuting T (.inl ha) hr (v p) hx
  have hV' (z) : (v z).val.hom (aT) = proj (mD (l z)) := ha ▸ he z
  refine frame_on_side T hl hle.ne' hV' hV hn hc (fixed_cuff_trace hb hc hV) ?_ hr hs hp
  have hC : ContinuousAt (fun z => mD (l z)) p :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k =>
        (Entries.diag hl i k).continuousAt)
  refine return_trace (hC.mul hc) hl ?_
  intro z
  obtain ⟨d, hd⟩ := isConj_iff.mp hd
  have h := congrArg (v z).val.hom hd
  simp only [map_mul, map_inv, he, hV', ← hV] at h
  rw [map_mul]
  exact isConj_iff.mpr ⟨_, h⟩

theorem recover_loop_side {y : PSLAxis G.val} {S : CutSides y} {N : NonseparatingSides S}
    (h : adaptedLoop P S N)
    (hv : ContinuousAt v p) (hl : ContDiffAt ℝ 1 l p) (hle : 0 < l p)
    (he : ∀ z, (v z).val.hom y.deck = proj (mD (l z)))
    (hr : r ∈ componentStabilizer y S.left)
    (hx : ¬Commute ((v p).val.hom y.deck) ((v p).val.hom r))
    (hs : ContDiffAt ℝ 1 (fun z => Holonomy.test up ((v z).val.hom r)) p)
    (hp : 0 < Holonomy.test up ((v p).val.hom r)) :
    componentStabilizer y S.left ≤ smoothWords v p := by
  obtain ⟨B₀, h₀, h₁⟩ := return_basis h.1
  refine recover_return B₀ (congrArg Subtype.val h₀) ?_ ?_ hv hl hle he hr hx hs hp
  · rw [h₁]
    exact h.2
  rw [h₀, h₁, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  exact isConj_iff.mpr ⟨N.stableLetter⁻¹, by rw [inv_inv]; rfl⟩

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
