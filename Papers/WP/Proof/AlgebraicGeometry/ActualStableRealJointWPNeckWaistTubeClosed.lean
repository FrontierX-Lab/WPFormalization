import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeClass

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

theorem deckReduce_eq_iff {k : ℝ} (hk : 0 < k) (r s : ℝ) :
    deckReduce k r = deckReduce k s ↔ ∃ n : ℤ, (s - r) / k = n := by
  constructor
  · intro h
    refine ⟨⌊s / k⌋ - ⌊r / k⌋, ?_⟩
    unfold deckReduce at h
    rw [div_eq_iff hk.ne', Int.cast_sub]
    linarith
  rintro ⟨n, hn⟩
  have he := (div_eq_iff hk.ne').mp hn
  rw [show s = r + k * n by linarith, deckReduce_period hk]

theorem integer_closed : IsClosed (Set.range ((↑) : ℤ → ℝ)) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h₀ : (⌊x⌋ : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) (fun he => hx ⟨⌊x⌋, he⟩)
  filter_upwards [Ioo_mem_nhds h₀ (Int.lt_floor_add_one x)] with y hy
  rintro ⟨j, rfl⟩
  have h₁' : ⌊x⌋ < j := by exact_mod_cast hy.1
  have h₂ : j < ⌊x⌋ + 1 := by exact_mod_cast hy.2
  omega

theorem tubePoint_closed (S : List I₁) (hS : S.Nodup) (m₀ : X₁)
    {k : ℝ} (hk : 0 < k) :
    IsClosed {p : X₁ × X₁ | tubePoint hr F S m₀ k p.1 = tubePoint hr F S m₀ k p.2} := by
  let _ : T2Space (X₁) := F.chart.isEmbedding.t2Space
  let Q₀ := fun (i : I₁) (p : X₁ × X₁) =>
    (motion hr F S m₀ p.2 i - motion hr F S m₀ p.1 i) / k
  have hc (i) : Continuous (Q₀ i) :=
    (((continuous_apply i).comp ((motion_cont hr F S m₀).comp continuous_snd)).sub
      ((continuous_apply i).comp ((motion_cont hr F S m₀).comp continuous_fst))).div_const _
  have h := isClosed_eq ((slice_cont hr F S m₀).comp continuous_fst)
    ((slice_cont hr F S m₀).comp continuous_snd)
  convert h.inter (isClosed_iInter fun i => integer_closed.preimage (hc i)) using 1
  ext ⟨x, y⟩
  constructor
  · intro he
    change tubePoint hr F S m₀ k x = tubePoint hr F S m₀ k y at he
    obtain ⟨ha, hb⟩ := tubePoint_read hr F S hS m₀ k x
    obtain ⟨hc', hd⟩ := tubePoint_read hr F S hS m₀ k y
    rw [he, hc'] at ha
    rw [he, hd] at hb
    refine ⟨hb.symm, Set.mem_iInter.mpr fun i => ?_⟩
    obtain ⟨n, hn⟩ := (deckReduce_eq_iff hk _ _).mp (congrFun ha.symm i)
    exact ⟨n, hn.symm⟩
  rintro ⟨he, hq⟩
  change slice hr F S m₀ x = slice hr F S m₀ y at he
  change tubePoint hr F S m₀ k x = tubePoint hr F S m₀ k y
  unfold tubePoint
  rw [he]
  congr 1
  funext i
  obtain ⟨n, hn⟩ := Set.mem_iInter.mp hq i
  exact (deckReduce_eq_iff hk _ _).mpr ⟨n, hn.symm⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
