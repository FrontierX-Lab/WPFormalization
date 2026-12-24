import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistSlice

/-! Parallel periods with controlled energy at an arbitrarily small shift. -/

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

theorem waist_shift_radius {R : ℝ} (hR : 0 < R) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 16 ∧ ∀ u ∈ Icc (-σ) σ, ‖waistShift u‖ < R := by
  let σ := min (1 / 16 : ℝ) (R / 4)
  have hσ : σ ≤ 1 / 16 := min_le_left ..
  refine ⟨σ,by unfold σ; positivity,hσ,?_⟩
  intro u hu
  have hh : ‖-(u : ℂ) * Complex.I‖ ≤ σ := by
    rw [norm_mul,norm_neg,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
    exact abs_le.mpr hu
  exact (Complex.norm_log_one_add_half_le_self
    (hh.trans (hσ.trans (by norm_num)))).trans_lt
    (by linarith [show σ ≤ R / 4 from min_le_right ..])

theorem waist_narrow_average {f : ℝ × ℝ → ℝ} {L σ : ℝ} (hL : 0 < L)
    (hi : IntegrableOn f (waistRectangle L)) (hf : ∀ p, 0 ≤ f p)
    (hσ : 0 < σ) (hσ' : σ ≤ 1 / 16) :
    ∃ u ∈ Icc (-σ) σ, (∫ r in (0 : ℝ)..L, f (u, r)) ≤
      (2 * σ)⁻¹ * (∫ p in waistRectangle L, f p) := by
  let D := Icc (-σ) σ
  have hd : volume D ≠ 0 := by
    rw [Real.volume_Icc,ENNReal.ofReal_ne_zero_iff]
    linarith
  have hk : volume D ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hs : D ×ˢ Ico (0 : ℝ) L ⊆ waistRectangle L :=
    Set.prod_mono (Icc_subset_Icc (neg_le_neg hσ') hσ') Subset.rfl
  have hsub := hi.mono_set hs
  have hbound : (∫ p in D ×ˢ Ico (0 : ℝ) L, f p) ≤ (∫ p in waistRectangle L, f p) :=
    setIntegral_mono_set hi (Eventually.of_forall hf) (Eventually.of_forall fun _ hx => hs hx)
  have hfi : IntegrableOn (fun u => ∫ r in Ico (0 : ℝ) L, f (u, r)) D := by
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hsub
    exact hsub.integral_prod_left
  obtain ⟨u,hu,h⟩ := exists_le_setAverage hd hk hfi
  refine ⟨u,hu,le_trans ?_ (mul_le_mul_of_nonneg_left hbound (by positivity))⟩
  have hm : (volume.real D)⁻¹ = (2 * σ)⁻¹ := by
    simp only [D,Real.volume_real_Icc]
    congr 1
    rw [max_eq_left (by linarith)]
    ring
  rw [setAverage_eq,hm,smul_eq_mul] at h
  rw [Measure.volume_eq_prod] at hsub ⊢
  rw [intervalIntegral.integral_of_le hL.le,← integral_Ico_eq_integral_Ioc,
    setIntegral_prod f hsub]
  exact h

theorem waist_narrow_slice (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hc : MarkedFlow.Control hr₁ i flow) {d : W} {A T : SL(2, ℝ)}
    (ha : NormalizesImageAxis (flow.f x).val d A)
    (hp : ∀ c : W, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d)
    (hs : physicalLength ((flow.f x).val.hom d) < 1 / 4)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (hd : ∀ u : ℍ, diskRead T (Axial.diagonal (physicalLength ((flow.f x).val.hom d)) • u) =
      flow.deck d (diskRead T u)) (v : V)
    {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 16) :
    let L := physicalLength ((flow.f x).val.hom d)
    ∃ u ∈ Icc (-σ) σ,
      (∫ r in (0 : ℝ)..L, (flow.waistLogQ T v r).re) =
        (∫ r in (0 : ℝ)..L, (flow.waistLineQ T v u r).re) ∧
      (∫ r in (0 : ℝ)..L, ‖flow.waistLineQ T v u r‖ ^ 2) ≤
        (2 * σ)⁻¹ * K.N.metrics.curvature 0 i x ![v, Jv v] := by
  obtain ⟨hi,hb⟩ := K.waist_quadratic_energy flow hK hN hc ha hp hs ht v
  obtain ⟨u,hu,h⟩ := waist_narrow_average ha.1 hi (fun _ => sq_nonneg _) hσ hσ'
  refine ⟨u,hu,?_,h.trans (mul_le_mul_of_nonneg_left hb (by positivity))⟩
  have hu' : u ∈ Icc (-(1 / 16) : ℝ) (1 / 16) :=
    Icc_subset_Icc (neg_le_neg hσ') hσ' hu
  have he := flow.waist_line_read hc ht hd ha.1 hs v hu'
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  exact mul_left_cancel₀ two_ne_zero he.symm

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
