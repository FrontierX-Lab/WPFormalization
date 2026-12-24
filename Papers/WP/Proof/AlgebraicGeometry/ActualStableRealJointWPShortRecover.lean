import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortAnalytic

/-! A short pair of punctures determines its orbit by the unit cusp period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit

open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut

local notation "M" => SL(2, ℝ)
variable {Γ : Subgroup SL(2, ℝ)} {a b d : Γ} {P A B : SL(2, ℝ)}


open ComplexEtale ComplexEtale.Forget

open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open Physical.Holonomy.Goldman.Periods.Filling Surface.Realizable
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => Collision.stable_succ hr
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "D₁" => Deck (Subtype.val (R₁))
variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (n + 1) (Collision.stable_succ hr)) 0)
local notation "Δ" => linearGroup (markedImage ρ)
local notation "L" => Surface.Realizable.lift ρ


open _root_.AlgebraicGeometry CategoryTheory Physical Surface
open Leading Leading.Fixed Leading.Fixed.Trinion
open WP.Geometry.Cohomology WP.V5.Local.Statements
open scoped Manifold ContDiff
local notation "S₁" => Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl)
local notation "c₁" => complexify (WP.dimension g (n + 1))


open Set MeasureTheory Physical.Surgery WP.V5.BoundaryRelabelProposal
open scoped ENNReal
variable {w : (Leading.Fixed.mk g (n + 1) (Collision.stable_succ hr) 0 (fun _ => le_rfl)).Words}
    {t : Fin n}

variable (hs : 2 < 2 * g + (n + 1))
local notation "Z" => (0 : Fin (n + 1) → ℝ)
local notation "U" => (fun x => Function.update Z 0 x)


local notation "S₂" =>
  Leading.Fixed.mk g (n + 1 + 1) (Collision.stable_succ hs) 0 (fun _ => le_rfl)

open WP.Analysis.DifferentialPolynomials Filter
open scoped _root_.Topology
local notation "N" => WP.boundaryVolumeModel topologicalPsiTheory

theorem recover_weighted {f p : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hp : AnalyticOnNhd ℝ p univ) (h : ∀ᶠ R in 𝓝[>] (0 : ℝ),
      (∫ x in (0 : ℝ)..R, x * f x) = ∫ x in (0 : ℝ)..R, x * p x) :
    f = p := by
  have hd (q : ℝ → ℝ) (hq : AnalyticOnNhd ℝ q univ) (y : ℝ) :
      HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, x * q x) (y * q y) y := by
    have hc : Continuous (fun x => x * q x) :=
      continuous_id.mul (continuous_iff_continuousAt.mpr fun x =>
        (hq x (mem_univ _)).continuousAt)
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  obtain ⟨r,hr',he⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp h
  have ha (y : ℝ) (hy : y ∈ Ioo 0 r) : f y = p y := by
    have hq : (fun t => ∫ x in (0 : ℝ)..t, x * f x) =ᶠ[𝓝 y]
        (fun t => ∫ x in (0 : ℝ)..t, x * p x) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun _ ht => he ht
    exact mul_left_cancel₀ hy.1.ne' ((hd f hf y).unique
      ((hd p hp y).congr_of_eventuallyEq hq))
  obtain ⟨z,h₀,hrz⟩ := exists_between (show 0 < r from hr')
  exact hf.eq_of_eventuallyEq hp (Filter.eventually_of_mem (Ioo_mem_nhds h₀ hrz) ha)

theorem cut_iff (i : Fin (n + 1)) :
    (∀ᶠ R in 𝓝[>] (0 : ℝ), outside hs i R =
      Drop.capVolume hs 0 (Z) (R ^ 2 / 2)) ↔
    ∀ x : ℝ, 0 ≤ x → (actualWPModuliMeasure g (n + 1) ((U) x) univ).toReal =
      boundaryValue g (n + 1) ((U) x) := by
  have ht : ∀ᶠ R in 𝓝[>] (0 : ℝ), 0 < R ∧ R ≤ 1 / 2 ∧ R ≤ bound := by
    filter_upwards [self_mem_nhdsWithin, Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num) |>
      mem_nhdsWithin_of_mem_nhds, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds bound_pos)]
      with R hR h₁' h₂'
    exact ⟨hR,le_of_lt h₁',le_of_lt h₂'⟩
  constructor
  · intro h
    obtain ⟨h₀,h₁'⟩ := analytic_opened (n := n) g
    have hv := recover_weighted h₁' h₀ (by
      filter_upwards [h,ht] with R he hR
      rw [exact_cut hs i hR.1 hR.2.1 hR.2.2, Drop.cap_length_integral,zero_opened] at he
      exact sub_right_inj.mp he)
    exact fun x hx => (numeric hs x hx).trans (congrFun hv x)
  · intro h
    filter_upwards [ht] with R hR
    rw [complementary hs i hR.1 hR.2.1 hR.2.2, Drop.cap_length_integral,zero_opened]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hR.1.le]
    exact fun x hx => congrArg (x * ·) (h x hx.1)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
