import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistLocalPower
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossVertical

/-! Keep exponential decay for the very same vector controlling the WP dual defect. -/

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


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Brody

open Tail Fibre.Position SepTree.Cutting
variable {g n : ℕ} (h : 2 < 2 * g + n) (i : Index (families (stable_succ h)))
local notation "h₁" => stable_succ h
local notation "F" => Drop.forget h
local notation "Q" => Drop.source h
local notation "P₀₀" => domains h
local notation "D₀" => Projection.model (stableSystem h) Q i
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "c₁" => complexify (WP.dimension g (n + 1))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₁" x:max => Pieces.curve (domains h₁) i x
local notation "Y₀" y:max => Pieces.curve P₀₀ idx y
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P₀₀ idx)
local notation "o₁" x:max => LocalChart.point (FramedChart.coordinates (Q i)) x
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P₀₀ idx)) y
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "P₀" => actualWPPeripheral g n h
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Old" => BorderedWP.MarkedRepresentation P₀ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "op" s:max => oldPoint (Δ s) ∘ OrbitSurface.projection (Δ s)
local notation "SL₂" => SL(2, ℝ)
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
attribute [local instance] PointedPrestableFamily.proper

local notation "V" => RealModel (WP.dimension g (n + 1))
local notation "oldV" => RealModel (WP.dimension g n)
local notation "β" => Deck (Subtype.val R₁)
local notation "o" => IsLocalRing.closedPoint ℂ

open WP.V5.Local.WeilPetersson
open Axial Axial.AxisClassification Axial.Classification

local notation "X₁" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₀)
local notation "pr₁" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₁)
local notation "pr₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "mk₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)
local notation "old" y:max => m₀ (c₁ y)

local notation "W" => Model (WP.dimension g n)
local notation "E" => W × ℂ
local notation "Germ" => System.FamilyGerm (P := domains h) (j := idx)

variable {H : Model (WP.dimension g n) × ℂ →
      Point ((domains h).family ((Drop.forget h).onIndex i)).family.prestable.curve}
    {c : Point ((domains h).family ((Drop.forget h).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ}

local notation "mk₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₁)
local notation "fresh" v:max => Projection.total F i (c₁ v) (o₁(c₁ v) ≫ mk₁ 0)
local notation "prior" v:max t:max => o₀(old v) ≫ mk₀ t
local notation "axisAt" ρ:max a:max b:max l:max s:max =>
  hyperbolicAxis (Subtype.val (lift ρ (b * a))) l s
local notation "waistAt" y:max f:max w:max => Projection.total F i (c₁ y) (plane h₁ i f w)

open Surface.Path
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped Real
local notation "Ω" => (2 * (π : ℂ) * Complex.I)


open Drop Drop.Genus Physical Physical.Boundary Physical.Liouville
attribute [local instance] finiteType
local notation "position" => spinPosition h (i := i)
local notation "Jv" v:max => SmoothCurves.rotation (WP.dimension g (n + 1)) v


open WP.Geometry.HyperbolicBoundary
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 6000000 in
-- Apply the two marked presentations, the common chart, and the narrow energy slice at the same y.
theorem waist_local_exp {x : V} (hx : x ∈ (realDiagram (arrows h)).chart i)
    (t : Fin n) {a₀ : ℝ} (K : MeasuredCut h t a₀)
    (hK : ActualReflection h₁ K.J) (hN : GoodPotential h₁ K.N)
    (hz : (sectionAt h t).coord i x = 0) (ε : ℝ) (N : ℕ) :
    ∃ (Y : V → V) (δ C D κ B : ℝ),
      0 < δ ∧ 0 < C ∧ 0 < D ∧ 0 < κ ∧ 0 < B ∧ ∀ᶠ y in 𝓝 x,
      y ∈ K.strip i → K.moment i y < δ →
      let m := K.moment i y
      let θ := collisionAngular h t ε i y
      let E' := -(localized h t ε).curvature.val i y
      fderiv ℝ ((F).chartMap i) y (Y y) = 0 ∧
      ‖Y y‖ * Real.exp (8 * κ / Real.sqrt (2 * m)) < B ∧
      ‖Y y‖ ≤ C * m ^ N ∧ ‖θ ![Y y] - 1‖ ≤ C * m ^ N ∧
      ‖Physical.Weak.capSlot E' (Y y)‖ ≤ C * m ^ N ∧
      ∀ v, (K.spinGap i y (Y y) v) ^ 2 ≤ D * m ^ N * K.N.metrics.curvature 0 i y ![v, Jv v] := by
  obtain ⟨H,c,r,R,C,η,κ,δ,hr,hR,hC,hη,hκ,hδ,hR',hH,ht,hU⟩ :=
    waist_common_disc h i hx t K hz
  obtain ⟨Y,a,B,C',_,hB,hC',hY⟩ :=
    MeasuredCut.waist_spin_weights i K ε (2 * N) hκ hr hx hz hH ht
  obtain ⟨B₀,hB₀,hv₀⟩ := MeasuredCut.cross_vertical i hx hz hH ht
  obtain ⟨δ',D,hd,hD,hF⟩ := K.waist_error_power hK hN i (2 * N) hη hκ hr hC hB.le hR
  refine ⟨Y,(min δ δ') ^ 2 / 2,C' * 2 ^ N,D * 2 ^ N,κ,B₀ * (4 * r),
    by positivity,by positivity,by positivity,hκ,by positivity,?_⟩
  filter_upwards [hU,hY,hv₀] with y hy hw hv₀'
  intro hi hm m θ E'
  let _ := hi.1.2.2
  obtain ⟨flow,hc⟩ := controlled_flow h₁ i y hi.1.2
  obtain ⟨d,A,T,M,e,p,b,ha,hb,hA,hl,hM,hn,hp,hL,hs',hm',ht',hd',hv⟩ :=
    waist_marked_product h i t K flow hc hi
  let L := physicalLength ((flow.f y).val.hom d)
  have hsmall : L < min δ δ' := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [hm'] at hm
    exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mp hm
  have heq : L ^ (2 * N) = 2 ^ N * m ^ N := by
    rw [pow_mul,← mul_pow]
    congr 1
    unfold m
    rw [hm']
    ring
  obtain ⟨hG,hV,hW,hf⟩ := hy
  have hshort := hf hi.1 hi.1.2.2 (flow.f y) e p b ha hb (M*A) hA
    (hl.trans_lt (lt_min_iff.mp hsmall).1) (by rw [hl]; exact hm')
  obtain ⟨G,k,hk,hg,he,hw',hexp,himg,hbound⟩ := hshort
  have hΔ : Genus.spinGap h i t c (c₁ y) = (c (fresh y)).2 - (c (prior y t)).2 := by
    rw [show fresh y = position (c₁ y) from total_zero h hi.1.1]
    rfl
  obtain ⟨hu,hspeed,_,hvel,_,hB',_,_,hsize⟩ := hw hi.1
  rw [hΔ] at hvel hB' hsize
  rw [hl] at hexp hbound
  obtain ⟨h₁',h₂',h₃'⟩ := hsize L hL hexp
  rw [heq,← mul_assoc] at h₁' h₂' h₃'
  have hv' := hv₀' _ hu hspeed
  rw [hΔ] at hv'
  have hexp' : ‖Y y‖ * Real.exp (8 * κ / Real.sqrt (2 * m)) < B₀ * (4 * r) := by
    have heL : Real.sqrt (2 * m) = L := by
      unfold m
      rw [hm',show 2 * (physicalLength ((flow.f y).val.hom d) ^ 2 / 2) = L ^ 2 by
        unfold L; ring,Real.sqrt_sq hL.le]
    rw [heL]
    refine (mul_le_mul_of_nonneg_right hv' (Real.exp_pos _).le).trans_lt ?_
    rw [mul_assoc]
    apply mul_lt_mul_of_pos_left _ hB₀
    linarith only [hexp]
  refine ⟨hu,hexp',h₁',h₂',h₃',fun v => ?_⟩
  obtain ⟨u,_,hseg,herr⟩ := hF y flow hc hn hp hs' ht' hd' hv _ G k _
    (lt_min_iff.mp hsmall).2 (norm_nonneg _) hexp hB' hk hg hbound v
  have hj := waist_gap_line h i hi.1 t K hK hN hr hη hR' hG hV hW hu hvel
    flow hc e M hA hM ht' hk hg he hw' himg v u (by rw [hl]; exact hseg)
  rw [hl] at hj
  change _ ≤ D * L ^ (2 * N) * _ at herr
  rw [heq,← mul_assoc] at herr
  rw [hj]
  exact herr

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
