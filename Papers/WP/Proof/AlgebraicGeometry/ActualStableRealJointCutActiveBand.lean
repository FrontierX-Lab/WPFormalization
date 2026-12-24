import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkedCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLiftPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeroTracks

/-! Local rotation fields in a physical short-cuff chart. -/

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


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
open Boundary Holonomy
variable {p q : Fin n} {x : RealModel (WP.dimension g n)}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}


theorem active_band (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q)
    {a : ℝ} (ha : a ≤ (turnRadius / 2) ^ 2 / 2) (hm : Represented m x)
    {μ : V → ℝ} (he : ∀ᶠ z in 𝓝 x, μ z = pairMoment p q (forgetMarking (P₀) 0 (m z)))
    {θ : V → Alt d₀ 1} {H : V → Alt d₀ 2}
    (hθ : pairMoment p q (forgetMarking (P₀) 0 (m x)) < turnRadius ^ 2 / 2 →
      ContinuousAt θ x ∧ ContinuousAt H x) :
    BandActive a μ θ H x := by
  obtain ⟨D, T, I, ⟨F⟩, hv⟩ := marked_pair_coordinates h hs (m x) (fun _ : Unit => p)
    (fun _ => q) (fun _ => hp) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    turnRadius_pos (min_le_left _ _) (min_le_right _ _)
  have ht := hm.continuous.eventually hv
  by_cases hT : () ∈ T
  · let i : T := ⟨(), hT⟩
    have hc : ContDiffAt ℝ 1 μ x := by
      refine (((hm.cuff_regular F (I i)).pow 2).div_const (2 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [ht, he] with y hy hy'
      exact hy'.trans (hy.1 i).symm
    rcases lt_or_ge (μ x) (turnRadius ^ 2 / 2) with hh | hh
    · exact Or.inr ⟨hc, hθ (he.self_of_nhds ▸ hh)⟩
    have hr := turnRadius_pos
    exact Or.inl ((hc.continuousAt.eventually
      (lt_mem_nhds (show a < μ x by nlinarith))).mono fun _ hy => le_of_lt hy)
  left
  filter_upwards [ht, he] with y hy hy'
  exact ha.trans ((hy.2 () hT).trans_eq hy'.symm)

theorem active_turns (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q)
    {a : ℝ} (ha : a ≤ (turnRadius / 2) ^ 2 / 2)
    {μ : V → ℝ} (he : ∀ᶠ z in 𝓝 x, μ z = pairMoment p q (forgetMarking (P₀) 0 (m z)))
    {θ : V → Alt d₀ 1} {H : V → Alt d₀ 2} {Ω : Alt d₀ 2}
    (hr : ∀ D : ReferencePants (R₀) (P₀) g, ClassicalFNCoordinates D 0 →
      ∃ B : ClassicalFNCoordinates D 0, ContDiffAt ℝ 1 (coords B ∘ m) x ∧
        ∀ v w, Ω ![v, w] = cuffPairing B m x v w)
    (hn : liouville Ω ≠ 0)
    (hθ : pairMoment p q (forgetMarking (P₀) 0 (m x)) < turnRadius ^ 2 / 2 →
      ∀ (τ : V) (c : ℝ → V), c 0 = x → HasDerivAt c τ 0 →
        (∀ᶠ t in 𝓝 0, m (c t) = pairTurn h p q t (m x)) →
          θ x ![τ] = 1 ∧ ∀ v, H x ![τ, v] = 0) :
    Turns a μ θ H Ω x := by
  intro hu
  have hv : pairMoment p q (forgetMarking (P₀) 0 (m x)) < turnRadius ^ 2 / 2 := by
    rw [← he.self_of_nhds]
    nlinarith [turnRadius_pos]
  obtain ⟨D, i, ⟨F⟩, hi, hl⟩ := active_frame h hs hp (m x) hv
  obtain ⟨B, hc, hb⟩ := hr D F
  obtain ⟨τ, c, hz, hd, ht, hw⟩ := lift_pair h hs hi B hl hc Ω hb hn
  obtain ⟨h₁, h₂⟩ := hθ hv τ c hz hd ht
  refine ⟨τ, h₁, h₂, fun v => ?_⟩
  have he' : μ =ᶠ[𝓝 x] (fun z => pairMoment p q (forgetMarking (P₀) 0 (m z))) := he
  rw [he'.fderiv_eq]
  exact hw v

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
