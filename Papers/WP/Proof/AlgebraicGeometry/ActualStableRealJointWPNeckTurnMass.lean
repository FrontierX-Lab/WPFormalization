import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnBox

/-! Local finiteness for the period window, by the actual proper marking action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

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
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy

local notation "L₀" => I₀ → ℝ
variable (A : Phase h p q)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞}

theorem rest_finite (x : X₀) :
    ∃ S : Finset B₀, ∀ᶠ y in 𝓝 x, ∀ b, b ∉ S →
      rest h A (move (P₀) 0 C₀ b y) = 0 ∨ phase h A (move (P₀) 0 C₀ b y) ∉ Icc (-1) 1 := by
  classical
  let _ := (C₀).action
  let _ : ProperlyDiscontinuousSMul (B₀) (X₀) :=
    actual_fixed_bordered_marking_properlyDiscontinuous A.F (M₀) (fun _ => le_rfl)
  let _ : LocallyCompactSpace (PositiveFNDomain g n) :=
    (fnPositiveCone_open g n).locallyCompactSpace
  let _ : LocallyCompactSpace (X₀) := A.F.chart.isOpenEmbedding.locallyCompactSpace
  obtain ⟨K,hK,hs⟩ := rest_compact h A
  obtain ⟨U,hc,hU⟩ := exists_compact_mem_nhds x
  let W : Set B₀ := {b | ((b • ·) '' U ∩ K).Nonempty}
  have hw : W.Finite := finite_disjoint_inter_image hc hK
  refine ⟨hw.toFinset,?_⟩
  filter_upwards [hU] with y hy b hb
  by_cases hz : rest h A (move (P₀) 0 C₀ b y) = 0
  · exact Or.inl hz
  exact Or.inr fun ht => hb (hw.mem_toFinset.mpr ⟨_,⟨y,hy,rfl⟩,hs _ hz ht⟩)

def massTerm (b : B₀) (x : X₀) :=
  rest h A (move (P₀) 0 C₀ b x) * turnWindow (phase h A (move (P₀) 0 C₀ b x))

def mass (x : X₀) : ℝ := ∑' b, massTerm h A b x

theorem massTerm_nonneg (b : B₀) (x : X₀) : 0 ≤ massTerm h A b x :=
  mul_nonneg (rest_nonneg h A _) (turnWindow_nonneg _)

theorem mass_nonneg (x : X₀) : 0 ≤ mass h A x :=
  tsum_nonneg fun b => massTerm_nonneg h A b x

theorem mass_finite (x : X₀) :
    ∃ S : Finset B₀, ∀ᶠ y in 𝓝 x, ∀ b, b ∉ S → massTerm h A b y = 0 := by
  obtain ⟨S,hS⟩ := rest_finite h A x
  refine ⟨S,?_⟩
  filter_upwards [hS] with y hy b hb
  unfold massTerm
  rcases hy b hb with he|he
  · rw [he,zero_mul]
  rw [turnWindow_zero (fun h => he (Ioo_subset_Icc_self h)),mul_zero]

theorem mass_summable (x : X₀) : Summable (fun b => massTerm h A b x) := by
  obtain ⟨S,hS⟩ := mass_finite h A x
  exact summable_of_ne_finset_zero hS.self_of_nhds

theorem mass_marking (b : B₀) (x : X₀) :
    mass h A (move (P₀) 0 C₀ b x) = mass h A x := by
  have he (a : B₀) : massTerm h A a (move (P₀) 0 C₀ b x) = massTerm h A (a*b) x := by
    unfold massTerm
    rw [show move (P₀) 0 C₀ (a*b) x = move (P₀) 0 C₀ a (move (P₀) 0 C₀ b x) from
      (C₀).action.mul_smul a b x]
  unfold mass
  simp_rw [he]
  exact (Equiv.mulRight b).tsum_eq (fun a => massTerm h A a x)

theorem mass_regular {m : E → X₀} {x : E} (hk : k ≤ ∞) (hu : TurnPlot h (p := p) (q := q) k m x) :
    ContDiffAt ℝ k (mass h A ∘ m) x := by
  obtain ⟨S,hS⟩ := mass_finite h A (m x)
  have hv : ContDiffAt ℝ k (fun z => ∑ b ∈ S, massTerm h A b (m z)) x := by
    refine ContDiffAt.sum fun b _ => ?_
    obtain ⟨ha,hb⟩ := hu.2 A b
    exact ha.mul ((turnWindow_smooth.of_le hk).contDiffAt.comp x hb)
  apply hv.congr_of_eventuallyEq
  filter_upwards [hu.1.eventually hS] with z hz
  exact tsum_eq_sum hz

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
