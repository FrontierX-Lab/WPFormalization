import Papers.WP.Proof.Tight.JointCuspMerge
import Papers.WP.Proof.Tight.JointCuspChallenge

/-! A failure of the analytic insertion would give a shortest crossing pair
on a specific WP slice with no length-improving exchange. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspObstruction
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open CuspInner CuspChallenge CuspAxisTest WP.V5.Local.BorderedWP
open PositiveConvolution BoundaryConvolution CuspGluing

def Blocked (g p k : ℕ) : Prop :=
  ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val (p + (k + 1)))
    (E : ReferencePants R P g) (L : Fin p → ℝ)
    (i : Fin p) (J : Finset (Fin k)) (j : Fin 1 ↪ Fin (pantsDimension g (p + (k + 1))))
    (ρ : MarkedRepresentation P (Fin.append L (fun _ : Fin (k + 1) => 0)))
    (t : ℝ) (m : ℕ) (r : Fin p) (y : ActualSimpleOriginalCurve R.val),
    let a := E.axis (j 0)
    Stable g p ∧ (∀ s, 0 ≤ L s) ∧ CuspBounds.Labelled i J E j ∧
    Wall i P a ∧ 0 < t ∧ t ≤ L i ∧ t = physicalLength (ρ.val.hom a.deck) ∧
    LocalMinimum L i ρ a t ∧ Cross a y ∧ Counter L i ρ t m r y ∧
      First L i ρ t y ∧ ¬ Exchange L ρ a t m y

variable {g p k : ℕ}

set_option maxHeartbeats 2400000 in
-- Use the actual markings selected by the native WP coordinates.
set_option maxRecDepth 6000 in
-- The reference and both restriction maps have dependent boundary tuples.
theorem from_cell (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (i : Fin p) (J : Finset (Fin k)) (h : ¬ CellIntegral hs L k i J) :
    Blocked g p k := by
  obtain ⟨S, hS⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  obtain ⟨E, j, ι, hJ, ht, hReady, hi⟩ :=
    CuspMerge.cell hs i J L hL S (fun a b c u v => (hS a b c u v).2)
  have hw := CuspInner.wall i J hs E j hJ
  by_contra hn
  apply h
  apply hi
  intro x ρ hr hl τ hτ h₀ h₁
  let T (c : Fin 2) := actualWPPants _ _ (CuspShore.stable g i J hs c)
  let S₀ (c : Fin 2) := actualWPReference _ _ (CuspShore.stable g i J hs c)
  let Q₀ (c : Fin 2) := actualWPPeripheral _ _ (CuspShore.stable g i J hs c)
  have hu := transverse L g i J (S := S₀) Q₀ ι (E.axis ∘ j) hs E (ht 0) hw (ht 1)
    (T 0) (T 1) hReady x ρ hr τ hτ h₀ h₁
  by_contra hf
  obtain ⟨m, r, y, hy⟩ := CuspChallenge.obstruction L g i ρ (E.axis (j 0))
    (x.val 0) hs E hw hl hu hf
  exact hn ⟨_, _, E, L, i, J, j, ρ, x.val 0, m, r, y, hs, hL, hJ, hw, x.property 0,
    hl, hr, hu, hy⟩

def Failure (g p n : ℕ) : Prop :=
  ∃ h q k, Needed g p n h q (k + 1) ∧ 0 < k ∧ Blocked h q k

theorem through {n : ℕ} (hn : ¬ Failure g p n) : CellsThrough g p n := by
  intro h q k ha hk hs L hL i _ J
  by_contra hc
  exact hn ⟨h, q, k, ha, hk, from_cell hs L hL i J hc⟩

theorem coefficient (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (h : tightVolume jointTightRegions g p k L (fun _ => 0) /
      ((2 * Real.pi ^ 2 : ℝ) ^ (dimension g p + k) * (k.factorial : ℝ)) ≠
        realCoeff (momentTightG jointTheory g p L) k) : Failure g p k := by
  by_contra hn
  exact h (CuspGluing.coefficient (through hn) hs L hL)

theorem insertion (hs : Stable g p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (Y : ℝ) (hY : Y ∈ Ico 0 y₀)
    (h : tightGeneratingFunction jointTightRegions g p L (XR Y) ≠
      tightShiftedPolynomial jointTheory g p Y L) :
    ∃ n, Failure g p n := by
  by_contra! hn
  exact h (CuspGluing.insertion (fun n => through (hn n)) hs L hL Y hY)

end WP.V5.GenuineChildCut.CuspObstruction
end
