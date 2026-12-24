import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeClosed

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
variable (hr)
variable {D : ReferencePants (actualWPReference g (n + 1) (stable_succ hr))
    (actualWPPeripheral g (n + 1) (stable_succ hr)) g} (F : ClassicalFNCoordinates D 0)

theorem lattice_period {I Y' : Type} [Finite I] [DecidableEq I] {b : (I → ℝ) → Y'}
    {k : ℝ} (hp : ∀ j v, b (waistShift j k v) = b v)
    (v : I → ℝ) (z : I → ℤ) : b (v + fun i => k * (z i : ℝ)) = b v := by
  let _ := Fintype.ofFinite I
  have ht (j : I) (u : I → ℝ) : b (waistShift j (k * z j) u) = b u := by
    have hh : Periodic (fun t => b (waistShift j t u)) k := by
      intro t
      dsimp only
      rw [add_comm t, ← waistShift_sum, hp]
    have h := hh.zsmul (z j) 0
    simpa [waistShift, mul_comm] using h
  have he (T : Finset I) : b (v + ∑ j ∈ T, Pi.single j (k * (z j : ℝ))) = b v := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      rw [Finset.sum_insert hj, add_comm (Pi.single j _), ← add_assoc]
      exact (ht j _).trans ih
  have h : (∑ j : I, Pi.single j (k * (z j : ℝ))) = fun j => k * (z j : ℝ) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact Pi.single_eq_of_ne (Ne.symm hji) _
    simp
  exact h ▸ he Finset.univ

theorem tubePoint_agree (S : List I₁) (hS : S.Nodup) (m₀ : X₁)
    {k : ℕ} (hk : 0 < k) {Z : Type} [TopologicalSpace Z] {a b : Z → X₁} {x : Z}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (he : ∀ᶠ y in 𝓝 x, π₁ (a y) = π₁ (b y))
    (hh : PM(b x) < turnRadius ^ 2 / 2) :
    ∀ᶠ y in 𝓝 x, tubePoint hr F S m₀ k (a y) = tubePoint hr F S m₀ k (b y) ↔
      tubePoint hr F S m₀ k (a x) = tubePoint hr F S m₀ k (b x) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  by_cases h : tubePoint hr F S m₀ k (a x) = tubePoint hr F S m₀ k (b x)
  · obtain ⟨z, hz, hz'⟩ := (tubePoint_eq hr F S hS m₀ hk' _ _).mp h
    let c := fun y => waistStack hr F S (fun j => k * (z j : ℝ)) (a y)
    have hc : ContinuousAt c x := (waistStack_cont hr F S).continuousAt.comp
      (f := fun y => (a y, fun j => k * (z j : ℝ))) (ha.prodMk_nhds continuousAt_const)
    obtain ⟨u, hu, hπ⟩ := (marked_cover hr t).isLocalHomeomorphOn (b x) hh
    have hv : c x ∈ u.source := by unfold c; rwa [hz']
    filter_upwards [he, hc.eventually (u.open_source.eventually_mem hv),
      hb.eventually (u.open_source.eventually_mem hu)] with y hy hy₀ hy₁
    refine iff_of_true ((tubePoint_eq hr F S hS m₀ hk' _ _).mpr ⟨z, hz, u.injOn hy₀ hy₁ ?_⟩) h
    rw [← hπ]
    have hq := waistStack_integer hr F S (fun i => (k : ℤ) * z i) (a y)
    simp only [Int.cast_mul, Int.cast_natCast] at hq
    exact hq.trans hy
  have hu := (tubePoint_closed hr F S hS m₀ hk').isOpen_compl
  filter_upwards [(ha.prodMk_nhds hb).eventually
    (hu.eventually_mem (x := (a x, b x)) h)] with y hy
  exact iff_of_false hy h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
