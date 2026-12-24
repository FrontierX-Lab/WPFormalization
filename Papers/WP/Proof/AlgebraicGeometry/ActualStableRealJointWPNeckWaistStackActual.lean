import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackNear
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRawSubnet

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

set_option maxHeartbeats 1400000 in
-- All marked representatives are compared through the same reflection and collision chart.
theorem actual_stack (hK : ActualReflection h₁ K.J) (i : J₀) (x₀ : E)
    (hx₀ : x₀ ∈ (Y₀).chart i) (hz : (sectionAt hr t).coord i x₀ = 0)
    (U : Set E) (hU : U ∈ 𝓝 x₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in 𝓝 x₀, x ∈ interior hr i →
      ∀ m : E → X₁, Represented m x → (∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y)) →
      ∀ (D : ReferencePants (R₁) (P₁) g) (F : ClassicalFNCoordinates D 0)
        (S : List I₁), S.Nodup → (∀ j ∈ S, cuff D j (m x) < δ) →
        ∃ b : E → (A) → E, Continuous (uncurry b) ∧
          (∀ᶠ y in 𝓝 x, StackAt K i F S (m y) y (b y) ∧ ∀ v, b y v ∈ U) ∧
          ∃ p : ℕ, 0 < p ∧ ∀ j v, b x (waistShift j p v) = b x v := by
  obtain ⟨s, T, hT, ht, he, τ, hτ, h⟩ := reflected_projection hr K.J hK
  obtain ⟨k, hk⟩ := reflected_orbit hr s he τ hτ T ht hT
  have hx' : c₁ x₀ ∈ D₀ i := hx₀
  have hz' : transverseCoord hr t i (c₁ x₀) = 0 := by simpa [transverseCoord] using hz
  have hU' : (c₂) ⁻¹' U ∈ 𝓝 (c₁ x₀) :=
    (c₂).continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V₀, hV, W, hW, hl⟩ := stack_family hr t i hx' hz' _ hU'
  obtain ⟨L, hL, δ, hδ, hd⟩ := waistStack_near hr s he τ hτ T hT ht k hk _ d₀ W hW
  have hu : ∀ᶠ y in 𝓝 x₀, c₁ y ∈ V₀ ∧ ∀ hy : c₁ y ∈ D₀ i, (Q).orbit ⟨i, c₁ y, hy⟩ ∈ L :=
    (c₁).continuous.continuousAt.eventually
      ((show ∀ᶠ y in 𝓝 (c₁ x₀), y ∈ V₀ from hV).and (orbit_near hr i hx' hL))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hu] with x hu' hx m hm hm' D F S hS hs
  have hlen : S.length ≤ d₀ := by
    simpa only [List.toFinset_card_of_nodup hS, Fintype.card_fin] using S.toFinset.card_le_univ
  have hs' : ∀ᶠ y in 𝓝 x, ∀ j ∈ S, cuff D j (m y) < δ := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ S
    · exact ((hm.cuff_regular F j).continuousAt.eventually (gt_mem_nhds (hs j hj))).mono
        fun _ hy _ => hy
    exact Eventually.of_forall fun _ h' => (hj h').elim
  have hh := (hu'.and (interior_open hr i |>.eventually_mem hx)).and
    (hm'.and (hs'.and (represented_near (hr := hr) hm)))
  obtain ⟨r, hrc, hrr, hr₀⟩ := waist_clamp hh
  let M := m ∘ r
  have hmc : Continuous M := continuous_iff_continuousAt.mpr fun y =>
    (hrr y).2.2.2.continuous.comp hrc.continuousAt
  have he' (y) : (Q).orbit ⟨i, c₁ (r y), (hrr y).1.2.1⟩ = k (M y) := by
    have hw := (read_real K i (r y) (M y)).mpr ⟨(hrr y).1.2, (hrr y).2.1⟩
    obtain ⟨_, hw'⟩ := (read_reflected K τ k hk h i _ _).mp hw
    exact hw'
  let γ := fun y v => k (waistStack hr F S v (M y))
  have hc : Continuous (uncurry γ) := hk.1.comp ((waistStack_cont hr F S).comp
    ((hmc.comp continuous_fst).prodMk continuous_snd))
  have hp (y j v) : γ y (waistShift j 1 v) = γ y v := by
    unfold γ
    rw [waistStack_shift hr F S hS]
    by_cases hj : j ∈ S
    · have hv := waist_periodic hr hk F j (waistStack hr F S v (M y)) 0
      simpa [hj, waistTurn_zero] using hv
    simp [hj, waistTurn_zero]
  have hq (y v) : γ y v ∈ W ∧ smoothPoint hr (γ y v) := by
    have hm₀ : k (M y) ∈ L := (he' y) ▸ (hrr y).1.1.2 (hrr y).1.2.1
    exact ⟨hd (M y) hm₀ D F S hlen (hrr y).2.2.1 v, smooth_lift hr hk _⟩
  obtain ⟨d, hc', hd₀, hd', hp'⟩ := hl ((c₁) ∘ r) γ ((c₁).continuous.comp hrc) hc hp
    (fun y => ⟨(hrr y).1.1.1, (hrr y).1.2.1, by
      unfold γ; rw [waistStack_zero]; exact he' y⟩) hq
  let b := fun y v => c₂ (d y v)
  refine ⟨b, (c₂).continuous.comp hc', ?_, ?_⟩
  · filter_upwards [hr₀] with y hy
    refine ⟨⟨?_, (c₂).continuous.comp (hc'.comp (continuous_const.prodMk continuous_id)), ?_⟩,
      fun v => (hd' y v).1⟩
    · simp [b, hd₀, hy]
    intro v
    obtain ⟨_, hs₀, hq', _, hf⟩ := hd' y v
    have hm₀ : M y = m y := congrArg m hy
    have hR : readsPoint K i (c₁ (b y v)) (waistStack hr F S v (m y)) := by
      rw [read_reflected K τ k hk h]
      unfold b
      rw [ContinuousLinearEquiv.apply_symm_apply, ← hm₀]
      exact ⟨hs₀, hq'⟩
    obtain ⟨hin, he₀⟩ := (read_real K _ _ _).mp hR
    refine ⟨hin, he₀, ?_⟩
    unfold b
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hf
  obtain ⟨p, hp₀, hp₁⟩ := hp' x
  exact ⟨p, hp₀, fun j v => congrArg (c₂) (hp₁ j v)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
