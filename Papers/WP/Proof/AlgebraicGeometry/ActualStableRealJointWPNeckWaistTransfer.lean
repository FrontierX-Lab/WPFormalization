import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistDistance
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistLocalUnit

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
local notation "Z₁" => realDiagram (comparisons h₁)
local notation "s₀" e:max => OpenSmoothChartArrows.source (Y₀) e
local notation "t₀" e:max => OpenSmoothChartArrows.target (Y₀) e
local notation "a₀" e:max => OpenSmoothChartArrows.arrow (Y₀) e
local notation "d₁" e:max x:max => fderiv ℝ (a₀ e) x
local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

theorem projection_arrow (e : Arrow S₀) (x : E) (hx : x ∈ (Y₀).overlap e)
    (hs : x ∈ interior hr (s₀ e)) :
    K.projection (s₀ e) x = K.projection (t₀ e) ((a₀ e) x) := by
  obtain ⟨b, hi, hj, hb, he⟩ := source_arrow hr e hx
  have hu : x ∈ smoothOpen h₁ b.i := hi.symm ▸ (show x ∈ smoothOpen h₁ e.i from hs.2)
  have hm : K.projection b.i x = K.projection b.j ((Z₁).arrow b x) :=
    moduli_overlap hr K.waist K.J K.O b hb hu
  rw [hi, hj, he.self_of_nhds] at hm
  exact hm

set_option maxHeartbeats 650000 in
-- Derivative transport compares the marked lift and the differential of the chart map.
theorem short_velocity (e : Arrow S₀) {x τ : E} (hx : x ∈ (Y₀).overlap e)
    (hi : x ∈ interior hr (s₀ e)) (hn : liouville (Ω₁(s₀ e)x) ≠ 0)
    {m m' : E → X₁} (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, K.projection (s₀ e) y = π₁ (m y))
    (hm' : Represented m' ((a₀ e) x))
    (he' : ∀ᶠ y in 𝓝 ((a₀ e) x), K.projection (t₀ e) y = π₁ (m' y))
    (w : Outside.curves (P₁) 0 t.succ) (hw : Outside.distance (m x) w.val < 1 / 2)
    (ht : ∀ z, (Ω₁(s₀ e)x) ![τ, z] =
      -(Outside.distance (m x) w.val * fderiv ℝ (Lw m w) x z)) :
    liouville (Ω₁(t₀ e)((a₀ e) x)) ≠ 0 ∧
      ∃ v : Outside.curves (P₁) 0 t.succ,
      Outside.distance (m' ((a₀ e) x)) v.val = Outside.distance (m x) w.val ∧
      ∀ z, (Ω₁(t₀ e)((a₀ e) x)) ![(d₁ e x) τ, z] =
        -(Outside.distance (m' ((a₀ e) x)) v.val * fderiv ℝ (Lw m' v) ((a₀ e) x) z) := by
  let L := d₁ e x
  have hw' := scalar_compatible hr K.N K.height e x hx hi
  have hs : Function.Surjective L := by
    apply (LinearMap.surjective_of_injective (f := L.toLinearMap))
    intro u v h
    apply vector_unique (Ω₁(s₀ e)x) hn
    intro z
    rw [hw']
    change (Ω₁(t₀ e)((a₀ e) x)) (L ∘ ![u, z]) = (Ω₁(t₀ e)((a₀ e) x)) (L ∘ ![v, z])
    congr 1
    funext r
    fin_cases r
    · exact h
    rfl
  constructor
  · rw [hw', liouville_pullback] at hn
    exact right_ne_zero_of_mul hn
  have hj : ContDiffAt ℝ 1 (a₀ e) x :=
    (((Y₀).smooth e).contDiffAt (((Y₀).overlapOpen e).mem_nhds hx)).of_le (by simp)
  have hm'' : Represented (m' ∘ (a₀ e)) x := by
    obtain ⟨u, hu, hu'⟩ := hm'
    exact ⟨u ∘ (a₀ e), hu.comp hj rfl, hj.continuousAt.eventually hu'⟩
  have ho : ∀ᶠ y in 𝓝 x, π₁ (m y) = π₁ ((m' ∘ (a₀ e)) y) := by
    filter_upwards [((Y₀).overlapOpen e).eventually_mem hx,
      (interior_open hr _).eventually_mem hi, he, hj.continuousAt.eventually he']
      with y hy hy' hy₁ hy₂
    exact hy₁.symm.trans ((projection_arrow K e y hy hy').trans hy₂)
  obtain ⟨v, hv, hd⟩ := distance_match (hr := hr) hm hm'' ho w hw
  refine ⟨v, hv, ?_⟩
  change fderiv ℝ ((Lw m' v) ∘ (a₀ e)) x = _ at hd
  rw [fderiv_comp x ((Outside.distance_regular hm' v).differentiableAt one_ne_zero)
    (hj.differentiableAt one_ne_zero)] at hd
  intro z
  obtain ⟨u, rfl⟩ := hs z
  have hu := ht u
  rw [hw', ← hd, ← hv] at hu
  have hl : L ∘ ![τ, u] = ![L τ, L u] := by funext r; fin_cases r <;> rfl
  change (Ω₁(t₀ e)((a₀ e) x)) (L ∘ ![τ, u]) =
    -(Outside.distance (m' ((a₀ e) x)) v.val * fderiv ℝ (Lw m' v) ((a₀ e) x) (L u)) at hu
  rwa [hl] at hu

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
