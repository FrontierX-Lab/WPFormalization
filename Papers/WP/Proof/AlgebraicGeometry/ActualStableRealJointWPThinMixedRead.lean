import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedNeck

/-! Equate the mixed-slice pair threshold with the actual labelled orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open scoped UpperHalfPlane MatrixGroups

namespace Mixed

open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut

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
open _root_.AlgebraicGeometry CategoryTheory Physical Surface
open Leading Leading.Fixed Leading.Fixed.Trinion
open WP.Geometry.Cohomology WP.V5.Local.Statements
open scoped Manifold ContDiff
variable {L : Fin (n + 1) → ℝ} (hLen : ∀ i, 0 ≤ L i)
    (ρ : BorderedWP.MarkedRepresentation
      (actualWPPeripheral g (n + 1) (Collision.stable_succ hr)) L)
local notation "S₁" => Leading.Fixed.mk g (n + 1) h₁ L hLen
open Set Physical.Surgery


variable {w : (Leading.Fixed.mk g (n + 1) (Collision.stable_succ hr) L hLen).Words}
    {t : Fin n}
local notation "X" => toMarkedClass ρ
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
    exact find_orbit hr hLen ρ h hl a b ha hb ⟨hp,by nlinarith⟩
  rintro ⟨v,hv⟩
  obtain ⟨a,b,he,_,ha,hb⟩ := h.represent h.realized.some v.property
  rw [← he] at hv
  change physicalLength (ρ.val.hom (b * a)) ∈ Ioo 0 R at hv
  exact ⟨a,b,ha,hb,hv.1.ne',by nlinarith [hv.1,hv.2]⟩


theorem quotient_small (h : Ends (S₁) 0 t.succ w) {R : ℝ} (hR : 0 < R) (hl : R ≤ 1 / 2)
    (z : (S₁).X) :
    pairMoment 0 t.succ ((S₁).proj z) < R ^ 2 / 2 ↔
      ∃ v : MulAction.orbit (S₁).G w, (readWords z v.val).2 ∈ Ioo 0 R := by
  obtain ⟨σ,rfl⟩ := Quot.exists_rep z
  exact small_iff hr hLen σ h hR hl

end Mixed

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
