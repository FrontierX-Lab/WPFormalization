import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortSingle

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

open Set MulAction MeasureTheory Physical.Surgery
open scoped ENNReal
variable {w : (Leading.Fixed.mk g (n + 1) (Collision.stable_succ hr) 0 (fun _ => le_rfl)).Words}
  {t : Fin n}
local notation "X" => BorderedWP.toMarkedClass ρ
local notation "r₀" z:max => Prod.snd (readWords (S := S₁) (X) z)


theorem small_iff (h : Ends (S₁) 0 t.succ w) {R : ℝ} (hr' : 0 < R) (hl : R ≤ 1 / 2) :
    pairMoment 0 t.succ (toModuli ρ) < R ^ 2 / 2 ↔
      ∃ v : MulAction.orbit (S₁).G w, r₀ v.val ∈ Ioo 0 R := by
  have hc : R ^ 2 / 2 ≤ 1 := by nlinarith
  rw [pairMoment_lt _ _ ρ hc]
  constructor
  · rintro ⟨a,b,ha,hb,hn,hv⟩
    have hp : 0 < physicalLength (ρ.val.hom (b * a)) := by
      refine lt_of_le_of_ne ?_ (Ne.symm hn)
      unfold physicalLength
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨z,rfl⟩
      exact dist_nonneg
    exact find_orbit hr ρ h hl a b ha hb ⟨hp,by nlinarith⟩
  rintro ⟨v,hv⟩
  obtain ⟨a,b,he,_,ha,hb⟩ := h.represent h.realized.some v.property
  rw [← he] at hv
  change physicalLength (ρ.val.hom (b * a)) ∈ Ioo 0 R at hv
  exact ⟨a,b,ha,hb,hv.1.ne',by nlinarith [hv.1,hv.2]⟩

theorem count (h : Ends (S₁) 0 t.succ w) {R : ℝ} (hr' : 0 < R) (hl : R ≤ 1 / 2)
    (hh : R ≤ bound) :
    wordSeries w (fun z => (Ioo 0 R).indicator (fun _ => 1) z.2) (X) =
      {q | pairMoment 0 t.succ q < R ^ 2 / 2}.indicator (fun _ => 1) (toModuli ρ) := by
  rw [sum_orbit]
  by_cases he : toModuli ρ ∈ {q | pairMoment 0 t.succ q < R ^ 2 / 2}
  · obtain ⟨v,hv⟩ := (small_iff hr ρ h hr' hl).mp he
    rw [tsum_eq_single v]
    · rw [indicator_of_mem he]
      exact indicator_of_mem hv _
    intro u hu
    exact indicator_of_notMem (fun h' => hu (single hr ρ h hh h' hv)) _
  rw [indicator_of_notMem he]
  apply ENNReal.tsum_eq_zero.mpr
  intro u
  exact indicator_of_notMem (fun h' => he ((small_iff hr ρ h hr' hl).mpr ⟨u,h'⟩)) _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
