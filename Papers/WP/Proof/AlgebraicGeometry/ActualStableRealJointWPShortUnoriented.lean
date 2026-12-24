import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitOrientation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortRoot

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


open Leading.Fixed.Trinion

local notation "S₁" => Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl)

theorem same_label (i j : Fin (n + 1)) (u v x y : D₁)
    (hu : pslConjugateOrInverse ((P₁).generator i) u)
    (hx : IsConj u x)
    (hv : pslConjugateOrInverse ((P₁).generator j) v)
    (hy : pslConjugateOrInverse ((P₁).generator j) y)
    (h : Brief hr ρ (v * u)) (h' : Brief hr ρ (y * x)) : label u v = label x y := by
  rcases labelled_signed (S := S₁) hu with ha|ha
  · exact based_equal hr ρ i j u v x y ha (hx.symm.trans ha) hv hy h h'
  have hs : IsConj x⁻¹ u⁻¹ := by
    obtain ⟨d,hd⟩ := isConj_iff.mp hx.symm
    exact isConj_iff.mpr ⟨d,by rw [← hd]; group⟩
  have he := based_equal hr ρ i j u⁻¹ v⁻¹ x⁻¹ y⁻¹ ha (hs.trans ha)
    (labelled_inverse (S := S₁) hv) (labelled_inverse (S := S₁) hy) (brief_reverse hr ρ _ _ h)
    (brief_reverse hr ρ _ _ h')
  obtain ⟨c,hc,hd⟩ := label_eq.mp he
  exact label_eq.mpr ⟨c,by rw [← inv_inj,hc]; group,by rw [← inv_inj,hd]; group⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
