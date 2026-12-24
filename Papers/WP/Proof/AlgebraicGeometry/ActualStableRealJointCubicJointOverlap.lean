import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferPower
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointProjection

/-! Local paths between two copies of the actual cut atlas. -/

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
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁
local notation "c₁" => complexify d₁
local notation "I₁" => Index (families hr₁)

local notation "P₁" => actualWPPeripheral g (n + 1) hr₁
local notation "D₁" => actualWPPants g (n + 1) hr₁
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₁" i:max z:max => Pieces.curve (domains hr₁) i (c₁ z)
attribute [local instance] finiteType
open Sparse
local notation "Y₀" => realDiagram (arrows hr)
local notation "J₀" => SmoothCurves.rotation d₁

def PairPath (τ : Equiv.Perm (Fin (n + 1))) (i j : I₁) (φ : V → V) (x : V) :=
  ContDiffAt ℝ ∞ φ x ∧ φ x ∈ (Y₀).chart j ∧
    Function.Injective (fderiv ℝ φ x) ∧
    (∀ v, fderiv ℝ φ x (J₀ v) = J₀ (fderiv ℝ φ x v)) ∧
    ∀ᶠ z in 𝓝 x, Nonempty (relabelStableFamily (Y₁ i z) τ ⟶
      Pieces.curve (domains hr₁) j (c₁ (φ z)))

set_option maxHeartbeats 2100000 in
-- Identify the two chart families, keeping the same local disk coordinates.
theorem pair_path (τ : Equiv.Perm (Fin (n + 1))) {i : I₁} {x : V} (hx : x ∈ (Y₀).chart i) :
    ∃ (j : I₁) (φ : V → V), ∀ᶠ z in 𝓝 x, PairPath (hr := hr) τ i j φ z := by
  let R := Relabel.pairs τ (arrows hr) (StableReal.atlas hr₁) hr₁
  let U := realDiagram R
  obtain ⟨j,y,hy⟩ := real_covers (arrows hr) (StableReal.atlas hr₁) (relabelStableFamily (Y₁ i x) τ)
  let p := Relabel.index τ true i
  let q := Relabel.index τ false j
  have h₁ : x ∈ U.chart p := hx
  have h₂ : y.val ∈ U.chart q := y.property
  obtain ⟨e,ha,hb,ho,_⟩ := (real_overlap_iff R p q ⟨x,h₁⟩ ⟨y.val,h₂⟩).mp hy
  refine ⟨j,U.arrow e,?_⟩
  filter_upwards [(U.overlapOpen _).mem_nhds ho] with z hz
  refine ⟨(U.smooth e).contDiffAt ((U.overlapOpen _).mem_nhds hz),?_,?_,
    Area.derivative_rotate e hz,?_⟩
  · have hh : U.arrow e z ∈ U.chart e.j := U.mapsTo e hz
    rw [hb] at hh
    exact hh
  · exact (injective_iff_map_eq_zero _).mpr fun v hv =>
      Classical.byContradiction fun h => Area.derivative_ne_zero e hz h hv
  filter_upwards [(U.overlapOpen _).mem_nhds hz] with u hu
  have hh := Transfer.rel_arrow e hu
  rw [ha,hb] at hh
  exact hh

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
