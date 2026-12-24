import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStack
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePhaseRank
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCyclePatchUnique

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

def StackAt (i : J₀) {D : ReferencePants (R₁) (P₁) g} (F : ClassicalFNCoordinates D 0)
    (S : List I₁) (m : X₁) (y : E) (b : (A) → E) : Prop :=
  b 0 = y ∧ Continuous b ∧ ∀ u, b u ∈ interior hr i ∧
    K.projection i (b u) = π₁ (waistStack hr F S u m) ∧
    Subsingleton (Y i(b u) ⟶ Y i(b u))

theorem stack_unique (i : J₀) (b d : (A) → E) (hb : Continuous b) (hd : Continuous d)
    (h : ∀ u, b u ∈ interior hr i ∧ d u ∈ interior hr i ∧
      K.projection i (b u) = K.projection i (d u) ∧ Subsingleton (Y i(b u) ⟶ Y i(b u)))
    (h₀ : b 0 = d 0) : b = d := by
  funext u
  have hc : Continuous (fun r : ℝ => r • u) := by fun_prop
  simpa only [Function.comp_apply, one_smul] using K.patch_unique i _ _
    (hb.comp hc) (hd.comp hc) (fun r => h (r • u)) (by simpa using h₀) 1

theorem stack_germ (i : J₀) {x : E} (hx : x ∈ interior hr i)
    (hf : Subsingleton (Y i x ⟶ Y i x)) :
    ∃ U ∈ 𝓝 x, Set.InjOn (K.projection i) U := by
  obtain ⟨W, hW, _, h⟩ := separate_free (arrows hr) hx.1 hf
  refine ⟨_, inter_mem ((interior_open hr i).mem_nhds hx)
    ((c₁).continuous.continuousAt (x := x) hW), ?_⟩
  intro y hy z hz he
  unfold MeasuredCut.projection at he
  rw [K.J.point_eq h₁ _ _ hy.1.2, K.J.point_eq h₁ _ _ hz.1.2, K.J.classify] at he
  exact (c₁).injective (h _ hy.2 _ hz.2 he)

theorem stack_shift (i : J₀) {D : ReferencePants (R₁) (P₁) g}
    {F : ClassicalFNCoordinates D 0} {S : List I₁} (hS : S.Nodup)
    {m : E → X₁} {x : E} {b : E → (A) → E}
    (h : ∀ᶠ y in 𝓝 x, StackAt K i F S (m y) y (b y))
    (j : I₁) (hj : j ∈ S)
    {c : ℝ → E} (h₀ : c 0 = x) (hc : ContinuousAt c 0)
    (hm : ∀ᶠ r in 𝓝 (0 : ℝ), m (c r) = waistTurn F j r (m x)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), b (c r) = b x ∘ waistShift j r := by
  obtain ⟨hb, hc', he⟩ := h.self_of_nhds
  obtain ⟨hx, _, hf⟩ := he 0
  rw [hb] at hx hf
  obtain ⟨U, hU, hu⟩ := stack_germ K i hx hf
  have ht : Tendsto c (𝓝 0) (𝓝 x) := h₀ ▸ hc.tendsto
  have ht' : Tendsto (fun r => b x (waistShift j r 0)) (𝓝 (0 : ℝ)) (𝓝 x) := by
    have ht'' : Continuous (fun r => b x (waistShift j r 0)) := hc'.comp
      ((waistShift_regular j).continuous.comp (continuous_const.prodMk continuous_id))
    simpa [waistShift, hb] using ht''.tendsto 0
  filter_upwards [ht.eventually h, ht hU, ht' hU, hm] with r hy h₁' h₂' hm'
  have hv (u) : K.projection i (b (c r) u) = K.projection i (b x (waistShift j r u)) := by
    rw [(hy.2.2 u).2.1, (he _).2.1, hm', waistStack_comm,
      waistStack_shift hr F S hS, ite_eq_left hj]
  refine stack_unique K i _ _ hy.2.1
    (hc'.comp ((waistShift_regular j).continuous.comp (continuous_id.prodMk continuous_const)))
    (fun u => ⟨(hy.2.2 u).1, (he _).1, hv u, (hy.2.2 u).2.2⟩) ?_
  exact hu (hy.1.symm ▸ h₁') h₂' (hv 0)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
