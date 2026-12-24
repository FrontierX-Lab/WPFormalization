import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailDivision
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointTransport

/-! A holomorphic representative of the path exchanging the two fresh marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

open Drop
open Collision (stable_succ)
attribute [local instance] finiteType
variable (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₁" => WP.dimension g (n + 1)
local notation "d₂" => WP.dimension g (n + 2)
local notation "J₁" => Index (families h₁)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "W" => Model d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₂" => source h₁
local notation "Y₂" => realDiagram (arrows h₁)
local notation "F" => Drop.forget h₁
local notation "U" i:max => LocalChart.domain (FramedChart.coordinates (Q₂ i))
local notation "τ" => swapFresh n
variable {i j : Index (families (stable_succ (stable_succ hr)))}

open Drop.MeasuredCut Physical Physical.SmoothCurves WP.External WP.External.TopPairing
open OpenSmoothChartArrows

set_option maxHeartbeats 2100000 in
-- Compare the relabelled atlas and its real diagram while retaining the complex inverse.
theorem tail_representative {x : V₂} (hx : x ∈ (Y₂).chart i) :
    ∃ (j : J₂) (f : W → W), AnalyticAt ℂ f (c₂ x) ∧
      Function.Surjective (fderiv ℂ f (c₂ x)) ∧
      ∀ᶠ y in 𝓝 x, PairPath (hr := h₁) τ i j ((c₂).symm ∘ f ∘ (c₂)) y := by
  let R := Relabel.pairs τ (arrows h₁) (StableReal.atlas h₂) h₂
  let A := realDiagram R
  obtain ⟨j,y,hy⟩ := real_covers (arrows h₁) (StableReal.atlas h₂)
    (relabelStableFamily ((Q₂).curve i (c₂ x)) τ)
  let p := Relabel.index τ true i
  let q := Relabel.index τ false j
  have hx₀ : x ∈ A.chart p := hx
  have hy₀ : y.val ∈ A.chart q := y.property
  obtain ⟨e,ha,hb,ho,_⟩ := (real_overlap_iff R p q ⟨x,hx₀⟩ ⟨y.val,hy₀⟩).mp hy
  let b := e.branch.change
  have hb₀ : c₂ x ∈ b.source := ho
  have hp := e.branch.analytic _ hb₀
  have hinv := e.branch.analytic_inv _ (b.map_source hb₀)
  have he : (b ∘ b.symm) =ᶠ[𝓝 (b (c₂ x))] id :=
    (b.open_target.eventually_mem (b.map_source hb₀)).mono fun _ h => b.right_inv h
  have hdf : DifferentiableAt ℂ b (b.symm (b (c₂ x))) := by
    rw [b.left_inv hb₀]
    exact hp.differentiableAt
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hdf hinv.differentiableAt,b.left_inv hb₀,fderiv_id] at hd
  refine ⟨j,b,hp,fun w => ⟨fderiv ℂ b.symm (b (c₂ x)) w,DFunLike.congr_fun hd w⟩,?_⟩
  change ∀ᶠ y in 𝓝 x, PairPath (hr := h₁) τ i j (A.arrow e) y
  filter_upwards [(A.overlapOpen _).mem_nhds ho] with z hz
  refine ⟨(A.smooth e).contDiffAt ((A.overlapOpen _).mem_nhds hz),?_,?_,
    Area.derivative_rotate e hz,?_⟩
  · have hh : A.arrow e z ∈ A.chart e.j := A.mapsTo e hz
    rw [hb] at hh
    exact hh
  · exact (injective_iff_map_eq_zero _).mpr fun v hv =>
      Classical.byContradiction fun h => Area.derivative_ne_zero e hz h hv
  filter_upwards [(A.overlapOpen _).mem_nhds hz] with u hu
  have hh := Transfer.rel_arrow e hu
  rw [ha,hb] at hh
  exact hh

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
