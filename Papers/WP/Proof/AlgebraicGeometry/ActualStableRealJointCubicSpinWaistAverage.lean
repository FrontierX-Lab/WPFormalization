import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistIntegral
import Mathlib.MeasureTheory.Integral.Average

/-! Choose a horizontal period with controlled quadratic energy. -/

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

local notation "Jv" v:max => SmoothCurves.rotation d₀ v

open Set

theorem waist_average {f : ℝ × ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hi : IntegrableOn f (waistRectangle L)) :
    ∃ u ∈ Icc (-(1/16) : ℝ) (1/16), (∫ r in (0 : ℝ)..L, f (u, r)) ≤
      8 * (∫ p in waistRectangle L, f p) := by
  let D := Icc (-(1/16) : ℝ) (1/16)
  have hd : volume D ≠ 0 := by unfold D; rw [Real.volume_Icc]; norm_num
  have hk : volume D ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hf : IntegrableOn (fun u => ∫ r in Ico (0 : ℝ) L, f (u, r)) D := by
    rw [waistRectangle,IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
    exact hi.integral_prod_left
  obtain ⟨u,hu,h⟩ := exists_le_setAverage hd hk hf
  refine ⟨u,hu,?_⟩
  have hm : (volume.real D)⁻¹ = 8 := by
    simp only [D,Real.volume_real_Icc]
    norm_num
  rw [setAverage_eq,hm,smul_eq_mul] at h
  rw [waistRectangle,Measure.volume_eq_prod] at hi ⊢
  rw [intervalIntegral.integral_of_le hL.le,← integral_Ico_eq_integral_Ioc,
    setIntegral_prod f hi]
  exact h

theorem waist_energy_slice (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hc : MarkedFlow.Control hr₁ i flow) {d : W} {A T : SL(2, ℝ)}
    (ha : NormalizesImageAxis (flow.f x).val d A)
    (hp : ∀ c : W, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d)
    (hs : physicalLength ((flow.f x).val.hom d) < 1/4)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (v : V) :
    let L := physicalLength ((flow.f x).val.hom d)
    ∃ u ∈ Icc (-(1/16) : ℝ) (1/16), (∫ r in (0 : ℝ)..L, flow.waistEnergy T v (u, r)) ≤
      8 * K.N.metrics.curvature 0 i x ![v, Jv v] := by
  obtain ⟨hi,hb⟩ := K.waist_quadratic_energy flow hK hN hc ha hp hs ht v
  obtain ⟨u,hu,h⟩ := waist_average ha.1 hi
  exact ⟨u,hu,h.trans (mul_le_mul_of_nonneg_left hb (by norm_num))⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
