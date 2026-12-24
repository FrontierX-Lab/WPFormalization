import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRecoverWords

/-! A trinion basis and a single probe determine regularity of all words on that side. -/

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

theorem probe_noncommuting (ha : aT = a ∨ aT = a⁻¹) (hr : r ∈ K)
    (u : Raw) (hx : ¬Commute (u.val.hom a) (u.val.hom r)) :
    ¬Commute (u.val.hom a) (u.val.hom (bT)) := by
  let H := (Subgroup.centralizer ({u.val.hom a} : Set PSL2)).comap u.val.hom
  intro h
  have h₁ : aT ∈ H := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rcases ha with ha | ha
    · rw [ha]
    rw [ha, map_inv, inv_mul_cancel, mul_inv_cancel]
  have h₂ : bT ∈ H := Subgroup.mem_centralizer_singleton_iff.mpr h.symm.eq
  have he : u.val.hom r ∈ Subgroup.centralizer ({u.val.hom a} : Set PSL2) :=
    all_free_words T h₁ h₂ hr
  exact hx (Subgroup.mem_centralizer_singleton_iff.mp he).symm

theorem frame_on_side (hl : ContDiffAt ℝ 1 l p) (he : l p ≠ 0)
    (ha : ∀ z, (v z).val.hom (aT) = proj (mD (l z)))
    (hb : ∀ z, proj (B z) = (v z).val.hom (bT)) (hn : B p 0 1 ≠ 0)
    (hc : ContinuousAt B p)
    (ht : ContDiffAt ℝ 1 (fun z => tr(B z)) p)
    (hu : ContDiffAt ℝ 1 (fun z => tr(mD (l z) * B z)) p)
    (hr : r ∈ K)
    (hs : ContDiffAt ℝ 1 (fun z => Holonomy.test up ((v z).val.hom r)) p)
    (hp : 0 < Holonomy.test up ((v p).val.hom r)) : K ≤ smoothWords v p := by
  obtain ⟨s, hs'⟩ := normalize_scale hl he hc hn ht hu
  have h : K ≤ smoothWords (conjugated v (mD ∘ s)) p := by
    apply all_free_words T
    · refine ⟨_, Entries.diag hl, Eventually.of_forall fun z => ?_⟩
      dsimp only
      rw [conjugated_hom, ha, Function.comp_apply, ← map_inv, ← map_mul, ← map_mul,
        diagonal_inv, ← diagonal_add, ← diagonal_add, show -s z + l z + s z = l z by ring]
    refine ⟨_, hs', Eventually.of_forall fun z => ?_⟩
    dsimp only
    rw [conjugated_hom, map_mul, map_mul, map_inv, hb, Function.comp_apply]
  exact h.trans (undo_scale v (read_scale (h hr) hs hp))

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
