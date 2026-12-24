import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinOrderedSite

/-! On arbitrarily short boxes, use one ordered family and a bounded common site. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open Set Function
open scoped UpperHalfPlane MatrixGroups
open Leading Leading.Fixed Leading.Fixed.Trinion
open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open Graft Physical.Surgery WP.V5.Local.BasedCarrier
open scoped ENNReal
namespace Torus

open PairList Sweep Cutting WP.Analysis.DifferentialPolynomials
open ComplexEtale ComplexEtale.Forget
variable {g n : ℕ} (hg : 3 ≤ g) (q : List (Fin n × ℝ))
local notation "r₀" => q.map Prod.snd
local notation "K₀" => Fin (r₀).length
local notation "u₀" => Fin (n + q.length)
variable (hd : (q.map Prod.fst).Nodup)
local notation "E₀" => orderedPairs hg q hd
local notation "p₀" => fun i : K₀ => (((E₀) (i,false)).val : u₀)
local notation "q₀" => fun i : K₀ => (((E₀) (i,true)).val : u₀)
local notation "a₀" => fun i : K₀ => ((r₀).get i) ^ 2 / 2
local notation "h₀" => (show 2 < 2 * g + (n + q.length) by omega)
local notation "h₁" => (show 2 < 2 * g + n by omega)


set_option maxHeartbeats 1300000 in
-- Use the same bounded potential and all transverse charts for every tolerance.
theorem ordered_comparison (hn : 0 < n) (hr : radii q) (hl : ∀ z ∈ q, z.2 < width) :
    Comparison hg q hd ↔
      boxIntegral (labelMass g n) q 0 = boxIntegral (boundaryValue g n) q 0 := by
  obtain ⟨hb,ha⟩ := tiny_bounds q hr hl
  constructor
  · rintro ⟨b,W,X,A,_,hA,h⟩
    rw [physical_box hg q h₀ W (E₀) hn hb hd ha X A hA]
    by_contra he
    have hp := abs_pos.mpr (sub_ne_zero.mpr he)
    obtain ⟨ε,_,_,ht⟩ := h _ (half_pos hp)
    rw [← Transfer.compact_box h₁ ε q hd] at ht
    exact (not_lt.mpr ht) (half_lt_self hp)
  intro he
  let _ := actual_compact h₀
  obtain ⟨b,⟨W⟩⟩ := (domains h₀).finite_cover (comparisons h₀)
  obtain ⟨X,hX⟩ := bounded_site h₀ W (by unfold WP.dimension; omega)
  choose A hA using fun i => transverse_atlas h₀ (by omega) ((separated hg q (E₀)).1 i)
  refine ⟨b,W,X,A,hX,hA,?_⟩
  intro δ hδ
  refine ⟨δ / 2,half_pos hδ,half_lt_self hδ,?_⟩
  rw [← Transfer.compact_box h₁ _ q hd,
    ← physical_box hg q h₀ W (E₀) hn hb hd ha X A hA,he,sub_self,abs_zero]
  exact hδ.le

theorem ordered_iff : HigherBoundary ↔
    ∀ (g n : ℕ) (hg : 3 ≤ g), 0 < n → ∀ q : List (Fin n × ℝ), 0 < q.length →
      2 * n + q.length ≤ 3 * g - 3 → ∀ hd : (q.map Prod.fst).Nodup,
      radii q → (∀ z ∈ q, z.2 < width) → Comparison hg q hd := by
  constructor
  · intro h g n hg hn q _ _ hd hr hl
    apply (ordered_comparison hg q hd hn hr hl).mpr
    exact box_congr (fun L => actual_measured_from_three.mpr h g n L
      (by unfold WP.Stable; omega)) q hr 0 (fun _ => le_rfl)
  intro H
  apply higher_of_tiny_boxes width_pos
  intro g n hg hn q hp hs hd hr hl
  exact (ordered_comparison hg q hd hn hr hl).mp (H g n hg hn q hp hs hd hr hl)

end Torus

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
