import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortCount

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

theorem quotient_count (h : Ends (S₁) 0 t.succ w) {R : ℝ} (hr' : 0 < R) (hl : R ≤ 1 / 2)
    (hh : R ≤ bound) (x : (S₁).X) :
    wordSeries w (fun z => (Ioo 0 R).indicator (fun _ => 1) z.2) x =
      {q | pairMoment 0 t.succ q < R ^ 2 / 2}.indicator (fun _ => 1) ((S₁).proj x) := by
  obtain ⟨σ,rfl⟩ := Quot.exists_rep x
  exact count hr σ h hr' hl hh

theorem measured {T : List ℝ} (B : BoundaryList (S₁) 0 T) (j : Other T)
    (ht : (B.get j).val = t.succ) (h : Ends (S₁) 0 t.succ w)
    {R : ℝ} (hr' : 0 < R) (hl : R ≤ 1 / 2) (hh : R ≤ bound) :
    (S₁).ν {q | pairMoment 0 t.succ q < R ^ 2 / 2} =
      ∫⁻ x in Ioo 0 R, (exterior g j.val T x).content ∂Leading.ray := by
  have hk : Ends (S₁) 0 (B.get j).val w := ht.symm ▸ h
  have hm : MeasurableSet {q : (S₁).Q | pairMoment 0 t.succ q < R ^ 2 / 2} :=
    measurableSet_lt (measurable_pairMoment _ _) measurable_const
  have hv := (hk.integral B j _ (measurable_const.indicator measurableSet_Ioo :
    Measurable ((Ioo 0 R).indicator (fun _ => (1 : ℝ≥0∞))))).2
  simp_rw [quotient_count hr h hr' hl hh,(S₁).section_exists.choose_spec.2 _] at hv
  rw [lintegral_indicator hm,lintegral_const,Measure.restrict_apply_univ,one_mul] at hv
  rw [hv,← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro x
  by_cases he : x ∈ Ioo 0 R <;> simp [he]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
