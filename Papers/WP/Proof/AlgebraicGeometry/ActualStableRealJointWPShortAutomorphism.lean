import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortRootCenter

/-! A short labelled pair forces the stabilizer to be trivial. -/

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

local notation "π₀" => QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

variable {N : GeometricMarkingGroup (actualWPPeripheral g (n + 1) (Collision.stable_succ hr))}

theorem geometric_label (b : N.geometricAut) (j : Fin (n + 1)) {d : D₁}
    (hd : pslConjugateOrInverse ((P₁).generator j) d) :
    pslConjugateOrInverse ((P₁).generator j) (b.val d) := by
  obtain ⟨c,hc⟩ := ((N.geometric_mem _).mp b.property).1 j
  obtain ⟨w,hw|hw⟩ := hd
  · refine ⟨b.val w * c,Or.inl ?_⟩
    rw [hw,map_mul,map_mul,map_inv,hc]
    group
  refine ⟨b.val w * c,Or.inr ?_⟩
  rw [hw,map_mul,map_mul,map_inv,map_inv,hc]
  group

theorem short_inner (i j : Fin (n + 1)) (d : D₁)
    (hd : pslConjugateOrInverse ((P₁).generator j) d)
    (hs : Brief hr ρ (d * (P₁).generator i))
    (b : N.geometricAut) (A : M) (hA : Induces ρ b A) :
    mappingClassOf (P₁) N b = 1 := by
  obtain ⟨c,hc⟩ := ((N.geometric_mem _).mp b.property).1 i
  have ht : Brief hr ρ (b.val d * b.val ((P₁).generator i)) := by
    unfold Brief
    rw [← map_mul,hA,WP.V5.Local.CoreMarking.physicalLength_conjugate]
    exact hs
  have he := based_equal hr ρ i j _ _ _ _ (IsConj.refl _)
    (isConj_iff.mpr ⟨c,hc.symm⟩).symm hd (geometric_label hr b j hd) hs ht
  obtain ⟨u,hu,hu'⟩ := label_eq.mp he
  have hz (w : D₁) (hw : b.val w = u * w * u⁻¹) :
      (ρ.val.hom u)⁻¹ * π₀ A * ρ.val.hom w * ((ρ.val.hom u)⁻¹ * π₀ A)⁻¹ = ρ.val.hom w := by
    have hv := hA w
    rw [hw,map_mul,map_mul,map_inv] at hv
    calc
      _ = (ρ.val.hom u)⁻¹ * (π₀ A * ρ.val.hom w * (π₀ A)⁻¹) * ρ.val.hom u := by group
      _ = _ := by rw [← hv]; group
  have ha := root_center hr ρ i _ hs _ (hz _ hu)
    (hz _ (by rw [map_mul,hu',hu]; group))
  have hh : π₀ A = ρ.val.hom u := (inv_mul_eq_one.mp ha).symm
  rw [← map_one (mappingClassOf (P₁) N),eq_comm,class_iff]
  refine ⟨u,fun w => ρ.property.faithful ?_⟩
  change ρ.val.hom (b.val w) = ρ.val.hom (u * w * u⁻¹)
  rw [hA,hh,map_mul,map_mul,map_inv]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
