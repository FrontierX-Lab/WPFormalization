import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortChild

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

include hs in
theorem open_value (x : ℝ) :
    opened g (n + 1) x =
      actualWPModuliMeasure g (n + 1) ((U) x) univ * ENNReal.ofReal x := by
  rw [← volumeAt_ofFn _ _ hs, List.ofFn_succ]
  simp [opened, Function.update_of_ne, Fin.succ_ne_zero, List.ofFn_const]

local notation "S₂" =>
  Leading.Fixed.mk g (n + 1 + 1) (Collision.stable_succ hs) 0 (fun _ => le_rfl)

theorem interval (i : Fin (n + 1)) {R : ℝ} (hr' : 0 < R) (hl : R ≤ 1 / 2) (hh : R ≤ bound) :
    ((S₂).ν {q | pairMoment 0 i.succ q < R ^ 2 / 2}).toReal =
      ∫ x in (0 : ℝ)..R, x * (actualWPModuliMeasure g (n + 1) ((U) x) univ).toReal := by
  obtain ⟨hm,he⟩ := child hs i hr' hl hh
  have ha : (Leading.ray).restrict (Ioo 0 R) = volume.restrict (Ioo 0 R) :=
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self
  have hb : AEMeasurable (opened g (n + 1)) (volume.restrict (Ioo 0 R)) := ha ▸ hm.restrict
  have hf : ∀ᵐ x ∂volume.restrict (Ioo 0 R), opened g (n + 1) x < ⊤ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [open_value hs]
    refine ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr
      (actualWPModuliMeasure_finite _ _ _ hs ?_)) ENNReal.ofReal_lt_top
    intro j
    by_cases hj : j = 0
    · simpa [hj] using hx.1.le
    · simp [hj]
  rw [he,ha,← integral_toReal hb hf,intervalIntegral.integral_of_le hr'.le,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [open_value hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.1.le, mul_comm]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
