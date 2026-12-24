import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalChildRecursion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortMeasure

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

local notation "T₀" => List.replicate n (0 : ℝ)

def allCusps : BoundaryList (S₁) 0 T₀ where
  get := (indexAfter T₀).trans ((finCongr List.length_replicate).trans (allAfter n))
  length_eq j := by
    rw [getElem!_pos T₀ j.val (Finset.mem_range.mp j.property)]
    simp

def opened (g n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  volumeAt (g, x :: List.replicate (n - 1) 0) * ENNReal.ofReal x

theorem content_opened (g : ℕ) (j : Other T₀) (x : ℝ) :
    (exterior g j.val T₀ x).content = opened g n x := by
  have hj : j.val < n := by simpa using Finset.mem_range.mp j.property
  simp [exterior, Description.content, List.eraseIdx_replicate, hj, opened]

theorem child (t : Fin n) {R : ℝ} (hr' : 0 < R) (hl : R ≤ 1 / 2) (hh : R ≤ bound) :
    AEMeasurable (opened g n) Leading.ray ∧
    (S₁).ν {q | pairMoment 0 t.succ q < R ^ 2 / 2} =
      ∫⁻ x in Ioo 0 R, opened g n x ∂Leading.ray := by
  have hd : 0 < pantsDimension g (n + 1) := by unfold pantsDimension; omega
  let B := allCusps hr
  let j := B.get.symm ⟨t.succ,Fin.succ_ne_zero _⟩
  have ht : (B.get j).val = t.succ := congrArg Subtype.val (B.get.apply_symm_apply _)
  obtain ⟨u,hu⟩ := choose_ends (S := S₁) hd 0 t.succ (Fin.succ_ne_zero _)
  have hk : Ends (S₁) 0 (B.get j).val u := ht.symm ▸ hu
  constructor
  · have ha := (hk.integral B j (fun _ => 1) measurable_const).1
    simpa only [one_mul,content_opened] using ha
  · simpa only [content_opened] using measured hr B j ht hu hr' hl hh

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
