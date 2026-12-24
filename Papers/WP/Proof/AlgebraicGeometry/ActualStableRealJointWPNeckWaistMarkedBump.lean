import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistSliceRegular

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

structure MarkedBump (x : X₁) (U : Set X₁) where
  weight : X₁ → ℝ
  continuous : Continuous weight
  compact : HasCompactSupport weight
  inside : tsupport weight ⊆ U
  bounds : ∀ m, weight m ∈ Icc (0 : ℝ) 1
  center : ∀ᶠ z in 𝓝 x, weight z = 1
  regular : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z : Z} {m : Z → X₁},
    Represented m z → ContDiffAt ℝ 1 (weight ∘ m) z

include F in
theorem marked_bump (m₀ : X₁) (U : Set X₁) (hU : U ∈ 𝓝 m₀) :
    Nonempty (MarkedBump hr m₀ U) := by
  let _ : LocallyCompactSpace (PositiveFNDomain g (n+1)) :=
    (fnPositiveCone_open g (n+1)).locallyCompactSpace
  let _ : LocallyCompactSpace (X₁) := F.chart.isOpenEmbedding.locallyCompactSpace
  let _ : T2Space (X₁) := F.chart.isEmbedding.t2Space
  obtain ⟨L, ⟨hL, hc⟩, hsub⟩ := (compact_basis_nhds m₀).mem_iff.mp hU
  have he : _root_.Topology.IsEmbedding (waistFrame hr F) :=
    _root_.Topology.IsEmbedding.subtypeVal.comp (intrinsicFN F).chart.isEmbedding
  rw [he.nhds_eq_comap, mem_comap] at hL
  obtain ⟨V', hv, hv'⟩ := hL
  obtain ⟨r, hr', hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  let ψ : ContDiffBump (waistFrame hr F m₀) := ⟨r / 2, r, half_pos hr', half_lt_self hr'⟩
  have ht : tsupport (ψ ∘ waistFrame hr F) ⊆ L := by
    refine closure_minimal ?_ hc.isClosed
    intro y hy
    have h : waistFrame hr F y ∈ tsupport ψ := subset_tsupport ψ hy
    rw [ψ.tsupport_eq] at h
    exact hv' (hrs h)
  refine ⟨⟨ψ ∘ waistFrame hr F, ψ.continuous.comp he.continuous,
    hc.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hsub,
    fun _ => ⟨ψ.nonneg, ψ.le_one⟩, ?_, ?_⟩⟩
  · exact he.continuous.continuousAt.eventually ψ.eventuallyEq_one
  intro Z _ _ z m hm
  exact ψ.contDiff.contDiffAt.comp z (waistFrame_regular hr F hm)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
