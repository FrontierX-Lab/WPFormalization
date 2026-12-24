import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHorizontalUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHorizontalUniform

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Cohomology
open WP.Geometry.Prestable ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => Model d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "H₀" => cover hr
variable (t : Fin n)

open WP.External.TopPairing WP.External OpenSmoothChartArrows WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Surface Surface.Realizable Physical Physical.Surgery ShortExit
open Reflection Developing.Mirror Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "X₁" => BorderedWP.MarkedClass P₁ 0
local notation "I₁" => Fin d₀
local notation "β" => Deck (Subtype.val (R₁))
local notation "PM" y:max => pairMoment 0 (Fin.succ t) (forgetMarking (P₁) 0 y)

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Geometry.HyperbolicModel

open Physical.Boundary Physical.SmoothCurves Physical.Weak
open WP.V5.Local.WeilPetersson
variable {hr} {t} {a : ℝ} (K : MeasuredCut hr t a)
local notation "A" => Fin d₀ → ℝ
local notation "E" => RealModel d₀
local notation "π₁" => forgetMarking (P₁) 0
local notation "J" l:max => Cutoff.target (FiniteCover.piece (H₀) l)
local notation "σ" i:max => OpenLineSection.coord (sectionAt hr t) i
local notation "N" => Fin (Exists.choose (Drop.finite hr))
local notation "Y" i:max x:max => Pieces.curve (Q) i (c₁ x)
open Physical.Holonomy
namespace HorizontalPatch

theorem finite_cover (hK : ActualReflection h₁ K.J) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ L : N → Set E, (∀ l, IsCompact (L l)) →
      (∀ l, ∀ x ∈ L l, x ∈ ((H₀).piece l).realSupport ∧ x ∈ interior hr (J l) ∧
        K.moment (J l) x < δ) →
      ∃ S : Family K δ, ∀ l, ∀ x ∈ L l, 1 ≤ weightTotal S (J l) x ∧
        x ∈ unitRegion S (J l) := by
  classical
  filter_upwards [horizontal_patch_uniform K hK] with δ hδ L hc hi
  have hf (l : N) : ∃ S : Finset (HorizontalPatch K (J l) δ), ∀ x ∈ L l,
      1 ≤ patchSum S x := by
    let U := fun p : HorizontalPatch K (J l) δ => _root_.interior {y | p.weight y = 1}
    have hu : L l ⊆ ⋃ p, U p := by
      intro x hx
      obtain ⟨hs, ht, hm⟩ := hi l x hx
      obtain ⟨p, hp⟩ := hδ l x hs ht hm
      exact Set.mem_iUnion.mpr ⟨p, mem_interior_iff_mem_nhds.mpr hp⟩
    obtain ⟨S, hS⟩ := (hc l).elim_finite_subcover U (fun _ => isOpen_interior) hu
    refine ⟨S, fun x hx => ?_⟩
    obtain ⟨p, hp, hq⟩ := Set.mem_iUnion₂.mp (hS hx)
    have hw : p.weight x = 1 := show x ∈ {y | p.weight y = 1} from interior_subset hq
    exact hw.ge.trans (Finset.single_le_sum (f := fun p => p.weight x)
      (fun p _ => (p.bounds x).1) hp)
  choose S hS using hf
  refine ⟨S, fun l x hx => ?_⟩
  have hw := (hS l x hx).trans (weightTotal_ge S l x)
  exact ⟨hw, (hi l x hx).2.1, (zero_lt_one.trans_le hw).ne'⟩

end HorizontalPatch

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
