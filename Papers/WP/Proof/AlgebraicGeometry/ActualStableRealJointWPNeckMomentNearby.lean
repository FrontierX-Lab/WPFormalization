import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckNormalizePair

/-! Uniform persistence of inactive pairs below the physical cutoff. -/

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


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (h : 2 < 2 * g + n)

local notation "h₁" => stable_succ h
local notation "P₀" => actualWPPeripheral g n h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "β" => Deck (Subtype.val (actualWPReference g (n + 1) h₁))
local notation "β₀" => Deck (Subtype.val (actualWPReference g n h))
local notation "S₁" => (Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl))
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
open Leading.Fixed.Trinion.Walk WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
open ShortExit Physical.Surgery Leading.Fixed.Trinion
variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (n + 1) (stable_succ h)) 0)

open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.BorderedWP.TraceCoordinates
local notation "SL₂" => SL(2, ℝ)
local notation "proj" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "r₁" => actualWPReference g (n + 1) h₁
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift

theorem moment_nearby (i j : Fin (n + 1)) (hij : i ≠ j)
    {R c : ℝ} (hr : 0 < R) (hr' : R ≤ 1 / 2) (hm : R ≤ bound)
    (hc : c ≤ R ^ 2 / 2) (h₀ : c < pairMoment i j (toModuli ρ)) :
    ∀ᶠ σ in 𝓝 ρ, c ≤ pairMoment i j (toModuli σ) := by
  obtain ⟨S,hS,hf⟩ := finite_short_words h ρ i j
  let u := (P₁).generator i
  have hu : pslConjugateOrInverse ((P₁).generator i) u := ⟨1,Or.inl (by simp [u])⟩
  have hS' : ∀ᶠ σ in 𝓝 ρ, ∀ b ∈ S, pslConjugateOrInverse ((P₁).generator j) b →
      c < physicalLength (σ.val.hom (b * u)) ^ 2 / 2 := by
    refine (eventually_all_finite hS).mpr fun b _ => ?_
    by_cases hb : pslConjugateOrInverse ((P₁).generator j) b
    · have hn := (pair_positive h ρ i j hij u b hu hb).ne'
      have hh := (pairMoment_bounds i j (toModuli ρ)).2
      have hv := ((pairMoment_iff i j ρ hh).mp le_rfl u b hu hb).resolve_left hn
      have hx := ((continuous_pair_word ρ (b * u) hn).pow 2).div_const 2
      filter_upwards [hx.continuousAt.eventually (lt_mem_nhds (h₀.trans_le hv))] with σ hs
      exact fun _ => hs
    exact Eventually.of_forall fun _ he => (hb he).elim
  filter_upwards [hf,hS'] with σ hσ hw
  by_contra! hh
  obtain ⟨a,b,ha,hb,hL,hE⟩ := short_moment h σ i j hr hr' hm (hh.trans_le hc)
  have hL' : Brief h σ (b * a) := ⟨hL.1,hL.2.le.trans hm⟩
  obtain ⟨d,hd,hd'⟩ := normalize_pair h σ i j a b ha hb hL'
  obtain ⟨k,hk⟩ := hσ d hd hd'
  let v := u^k * d * (u^k)⁻¹
  have hv : pslConjugateOrInverse ((P₁).generator j) v :=
    (@pslConjugateOrInverse_equivalence (r₁).val).trans hd ⟨u^k,Or.inl rfl⟩
  have he : physicalLength (σ.val.hom (v * u)) = physicalLength (σ.val.hom (d * u)) := by
    rw [show v * u = u^k * (d * u) * (u^k)⁻¹ by unfold v; group]
    rw [map_mul,map_mul,map_inv,physicalLength_conjugate]
  have ht := hw v hk hv
  rw [he,brief_same_length h σ i j a b u d ha hb hu hd hL' hd',hE] at ht
  exact hh.not_ge ht.le


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
