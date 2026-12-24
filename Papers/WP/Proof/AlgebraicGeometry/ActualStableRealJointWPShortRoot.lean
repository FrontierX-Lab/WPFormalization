import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortOrbit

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


open WP.V5.Local.CoreMarking (physicalLength_conjugate)

theorem at_root (i j : Fin (n + 1)) (u v : D₁) (hu : IsConj u ((P₁).generator i))
    (hv : pslConjugateOrInverse ((P₁).generator j) v) (h : Brief hr ρ (v * u)) :
    ∃ d : D₁, pslConjugateOrInverse ((P₁).generator j) d ∧
      Brief hr ρ (d * (P₁).generator i) ∧ label u v = label ((P₁).generator i) d := by
  obtain ⟨z,hz⟩ := isConj_iff.mp hu
  let eq := @pslConjugateOrInverse_equivalence (R₁).val
  refine ⟨z*v*z⁻¹,eq.trans hv ⟨z,Or.inl rfl⟩,?_,label_eq.mpr ⟨z,hz.symm,rfl⟩⟩
  have he : z*v*z⁻¹ * (P₁).generator i = z*(v*u)*z⁻¹ := by rw [← hz]; group
  unfold Brief
  rw [he,map_mul,map_mul,map_inv,physicalLength_conjugate]
  exact h

theorem based_equal (i j : Fin (n + 1)) (u v x y : D₁)
    (hu : IsConj u ((P₁).generator i)) (hx : IsConj x ((P₁).generator i))
    (hv : pslConjugateOrInverse ((P₁).generator j) v)
    (hy : pslConjugateOrInverse ((P₁).generator j) y)
    (h : Brief hr ρ (v * u)) (h' : Brief hr ρ (y * x)) : label u v = label x y := by
  obtain ⟨d,hd,h₀,he⟩ := at_root hr ρ i j u v hu hv h
  obtain ⟨c,hc,h₁',he'⟩ := at_root hr ρ i j x y hx hy h'
  exact he.trans ((same_origin hr ρ i j d c hd hc h₀ h₁').trans he'.symm)

theorem brief_reverse (u v : D₁) (h : Brief hr ρ (v * u)) : Brief hr ρ (v⁻¹ * u⁻¹) := by
  have he : v⁻¹ * u⁻¹ = u * (v*u)⁻¹ * u⁻¹ := by group
  unfold Brief
  rw [he,map_mul,map_mul,map_inv,map_inv,physicalLength_conjugate,length_inv]
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
