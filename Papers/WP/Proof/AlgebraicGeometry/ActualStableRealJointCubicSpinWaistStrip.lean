import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistMean
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadePeriodPhysical

/-! A genuine primitive waist controls the moment derivative on the entire strip. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

open Physical OpenSmoothChartArrows MeasureTheory WP.External
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "V" => RealModel d₀
open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

open _root_.AlgebraicGeometry Physical.Holonomy Physical.Holonomy.Goldman
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open scoped MatrixGroups Matrix.Norms.Elementwise
local notation "W" => Deck (Subtype.val (actualWPReference g (n + 1) hr₁))
local notation "SL₂" => SL(2, ℝ)

variable {i : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}
    [Smooth ((domains (stable_succ hr)).curve i
      (complexify (WP.dimension g (n + 1)) x)).prestable.projection]
    (flow : Surface.Path.MarkedFlow (stable_succ hr) i x)

open scoped UpperHalfPlane
open Surface.Path Physical.Holonomy.Goldman.Periods.Filling.Developing

theorem waist_primitive (hx : x ∈ K.strip i) :
    ∃ (d : W) (A : SL₂), NormalizesImageAxis (flow.f x).val d A ∧
      (∀ c : W, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d) ∧
      K.moment i =ᶠ[𝓝 x] (fun y => physicalLength ((flow.f y).val.hom d) ^ 2 / 2) := by
  have h := K.strip_active i hx
  have he := K.flow_moment flow
  rw [he.self_of_nhds] at h
  obtain ⟨D, F, j, _, _, hm⟩ := active_model hr₁ K.stable
    (Fin.succ_ne_zero t).symm (toMarkedClass (flow.f x)) h
  obtain ⟨q, _, hq⟩ := (flow.regular _).frame (axial F (flow.f x) j)
  refine ⟨(D.axis j).deck, q x, hq.self_of_nhds, (D.axis j).primitive, ?_⟩
  have hc : ContinuousAt (fun y => toMarkedClass (flow.f y)) x :=
    continuous_quot_mk.continuousAt.comp flow.regular.continuous
  filter_upwards [he, hc.eventually hm] with y ha hb
  rw [ha]
  exact hb.2.2.1.trans (by rw [← chart_length F, F.actualLength])

theorem waist_derivative_bound (hc : MarkedFlow.Control hr₁ i flow) (hx : x ∈ K.strip i) :
    ∃ (d : W) (A T : SL₂),
      let L := physicalLength ((flow.f x).val.hom d)
      NormalizesImageAxis (flow.f x).val d A ∧ (∀ c : W, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d) ∧
      0 < L ∧ L < 1 / 4 ∧ K.moment i x = L ^ 2 / 2 ∧
      (∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u) ∧
      ∀ v (z : ℍ), z.im = 1 → |z.re| ≤ 1 →
        fderiv ℝ (K.moment i) x v ^ 2 ≤
          2048 * L ^ 3 * ∫ r in (0 : ℝ)..L, flow.waistDensity hc T v z r := by
  obtain ⟨d,A,ha,hp,he⟩ := K.waist_primitive flow hx
  obtain ⟨T,ht,hd⟩ := flow.waist_matrix d A ha
  let L := physicalLength ((flow.f x).val.hom d)
  have hL : 0 < L := ha.1
  have hM : K.moment i x = L ^ 2 / 2 := he.self_of_nhds
  have hS : L < 1 / 4 := by
    have h₀ : turnRadius ≤ 1 / 2 := min_le_left _ _
    nlinarith [hx.2, K.small, turnRadius_pos]
  refine ⟨d,A,T,ha,hp,hL,hS,hM,ht,fun v z hi hu => ?_⟩
  have hz : waistLine T z L = flow.deck d (waistLine T z 0) := by
    have h₀ : Axial.diagonal 0 • z = z := by
      apply UpperHalfPlane.ext
      rw [Axial.diagonal_smul, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
      simp
    rw [waistLine,waistLine,h₀]
    exact hd z
  have hl := ((flow.regular d).length
    (axial_of_frame _ A ha.1 ha.2)).differentiableAt one_ne_zero
  have hh (r : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 / 2) r r := by
    convert ((hasDerivAt_id' r).pow 2).div_const 2 using 1
    norm_num
  have hd' := ((hh _).comp_hasFDerivAt x hl.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd'
  have h₁ := flow.waist_mean_bound hc A T ht v z hi hu hL.le
  simp only [MarkedFlow.waistSpeed] at h₁
  rw [flow.length_period hc v d A ha (waist_line_smooth T z) (fun _ => diskRead_mem _ _) hz,
    neg_mul,neg_sq] at h₁
  rw [he.fderiv_eq,hd']
  exact h₁

theorem waist_pair_bound (hc : MarkedFlow.Control hr₁ i flow)
    (hx : x ∈ K.strip i) (hn : liouville (K.N.metrics.curvature 0 i x) ≠ 0) :
    ∃ (τ : V) (d : W) (A T : SL₂),
      let L := physicalLength ((flow.f x).val.hom d)
      K.connection i x ![τ] = 1 ∧
      (∀ v, K.bending i x ![τ,v] = 0) ∧
      (∀ v, K.N.metrics.curvature 0 i x ![τ,v] = -fderiv ℝ (K.moment i) x v) ∧
      NormalizesImageAxis (flow.f x).val d A ∧ (∀ c : W, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d) ∧
      0 < L ∧ L < 1 / 4 ∧ K.moment i x = L ^ 2 / 2 ∧
      (∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u) ∧
      ∀ v (z : ℍ), z.im = 1 → |z.re| ≤ 1 →
        K.N.metrics.curvature 0 i x ![τ,v] ^ 2 ≤
          2048 * L ^ 3 * ∫ r in (0 : ℝ)..L, flow.waistDensity hc T v z r := by
  obtain ⟨τ,hτ,hb,hQ⟩ := K.regular_turn i hx.1.2 hn (hx.2.trans (half_lt_self K.positive))
  obtain ⟨d,A,T,ha,hp,hL,hS,hm,ht,h⟩ := K.waist_derivative_bound flow hc hx
  refine ⟨τ,d,A,T,hτ,hb,hQ,ha,hp,hL,hS,hm,ht,fun v z hi hu => ?_⟩
  rw [hQ,neg_sq]
  exact h v z hi hu

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
