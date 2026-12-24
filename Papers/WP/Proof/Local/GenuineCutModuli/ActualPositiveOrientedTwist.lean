import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedParentCoordinates
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCuffMarkingNormalization
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredIntegralCuffAction

/-! Original oriented stabilizers commute with the full real physical
twist flow at each original cuff, in the selected measured chart. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CoreMarking
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (D : ReferencePants R P g)

local notation "Γ" => R.val

private theorem physical_twist_precompose_preserving_shores
    {L : Fin n → ℝ} (i : Fin (pantsDimension g n)) (f : MulAut (Deck Γ))
    (hAxis : f (D.axis i).deck = (D.axis i).deck)
    (hLeft : ∀ e ∈ FN.componentStabilizer (D.axis i) (D.sides i).left,
      f e ∈ FN.componentStabilizer (D.axis i) (D.sides i).left)
    (hRight : ∀ e ∈ FN.componentStabilizer (D.axis i) (D.sides i).right,
      f e ∈ FN.componentStabilizer (D.axis i) (D.sides i).right)
    (hLetter : ∀ S : NonseparatingSides (D.sides i),
      S.stableLetter⁻¹*f S.stableLetter ∈ FN.componentStabilizer (D.axis i) (D.sides i).left)
    (ρ τ x y : BorderedWP.MarkedRepresentation P L)
    (hx : x.val.hom = ρ.val.hom.comp f.toMonoidHom) (hy : y.val.hom = τ.val.hom.comp f.toMonoidHom)
    (t : ℝ) (h : BorderedWP.PhysicalTwistRelation D i ρ τ t) :
    BorderedWP.PhysicalTwistRelation D i x y t := by
  obtain ⟨A,h⟩ := h
  have hNorm (hA : NormalizesImageAxis ρ.val (D.axis i).deck A) :
      NormalizesImageAxis x.val (D.axis i).deck A := by
    change 0 < physicalLength (x.val.hom (D.axis i).deck) ∧
      x.val.hom (D.axis i).deck =
        physicalAxisTranslation A (physicalLength (x.val.hom (D.axis i).deck))
    rw [hx,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,hAxis]
    exact hA
  refine ⟨A,?_⟩
  rcases h with hS | ⟨S,hS,h⟩
  · refine Or.inl ⟨hS.1,hNorm hS.2.1,fun v => ?_,fun v => ?_⟩
    · rw [hx,hy]
      exact hS.2.2.1 ⟨f v.val,hLeft v.val v.property⟩
    · rw [hx,hy]
      exact hS.2.2.2 ⟨f v.val,hRight v.val v.property⟩
  · refine Or.inr ⟨S,hS,hNorm h.1,fun v => ?_,?_⟩
    · rw [hx,hy]
      exact h.2.1 ⟨f v.val,hLeft v.val v.property⟩
    · let k := S.stableLetter⁻¹ * f S.stableLetter
      have hK : τ.val.hom k = ρ.val.hom k := h.2.1 ⟨k,hLetter S⟩
      have hk : S.stableLetter*k = f S.stableLetter := by dsimp only [k]; group
      change y.val.hom S.stableLetter = physicalAxisTranslation A t * x.val.hom S.stableLetter
      rw [hx,hy]
      change τ.val.hom (f S.stableLetter) =
        physicalAxisTranslation A t * ρ.val.hom (f S.stableLetter)
      calc
        _ = τ.val.hom S.stableLetter * τ.val.hom k := by rw [←map_mul,hk]
        _ = _ := by rw [h.2.2,hK,mul_assoc,←map_mul,hk]

variable {L : Fin n → ℝ} (C : MeasurablePhysicalFNCoordinates D L)
  (M : GeometricMarkingGroup P)
  (B : BorderedWP.InversePrecompositionAction P L M)

local notation "p" => mappingClassOf P M
local notation "X" => BorderedWP.MarkedClass P L

/-- Moving any original oriented cuff stabilizer before or after
the real physical twist gives equal measured FN coordinates. -/
theorem positive_oriented_marking_commutes_physical_twist
    (i : Fin (pantsDimension g n)) (f : M.geometricAut)
    (d : Deck Γ) (hd : f.val (D.axis i).deck = d * (D.axis i).deck * d⁻¹)
    (x : X) (t : ℝ) :
    C.chart (BorderedWP.move P _ B (p f⁻¹)
      (C.chart.symm (borderedFNTwistCoordinate i (C.chart x) t))) =
      borderedFNTwistCoordinate i (C.chart (BorderedWP.move P _ B (p f⁻¹) x)) t := by
  let I : M.geometricAut := ⟨MulAut.conj d⁻¹,M.all_inner d⁻¹⟩
  let f₀ := I*f
  have hI : I ∈ M.inner := (M.inner_mem I).mpr ⟨d⁻¹,rfl⟩
  let : M.inner.Normal := M.inner_normal
  have hOne : p I = 1 := (QuotientGroup.eq_one_iff _).mpr hI
  have hOut : p f₀ = p f := by rw [show f₀ = I*f from rfl,map_mul,hOne,one_mul]
  have hInv : p f⁻¹ = p f₀⁻¹ := by rw [map_inv,map_inv,hOut]
  obtain ⟨hAxis,hLeft,hRight,hLetter⟩ := original_positive_cuff_normalized_marking R P (D.axis i)
    (D.sides i) (D.simple i) f.val ((M.geometric_mem _).mp f.property) d hd
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep x
  have hx : BorderedWP.toMarkedClass ρ = x := hρ
  obtain ⟨τ,hτ⟩ := C.physicalTwists ρ i t
  have hCoord : borderedFNTwistCoordinate i (C.chart x) t =
      C.chart (BorderedWP.toMarkedClass τ) := by
    rw [←hx,C.actualTwist _ _ _ _ hτ]
  rw [hInv,hCoord,C.chart.symm_apply_apply,←hx]
  let u : BorderedWP.MarkedRepresentation P L :=
    ⟨BorderedWP.precompose P _ f₀⁻¹ ρ,B.admissible f₀⁻¹ ρ⟩
  let v : BorderedWP.MarkedRepresentation P L :=
    ⟨BorderedWP.precompose P _ f₀⁻¹ τ,B.admissible f₀⁻¹ τ⟩
  change C.chart (B.action.smul (p f₀⁻¹) (BorderedWP.toMarkedClass τ)) =
    borderedFNTwistCoordinate i (C.chart (B.action.smul (p f₀⁻¹) (BorderedWP.toMarkedClass ρ))) t
  rw [B.on_representatives,B.on_representatives]
  change C.chart (BorderedWP.toMarkedClass v) =
    borderedFNTwistCoordinate i (C.chart (BorderedWP.toMarkedClass u)) t
  exact C.actualTwist u v i t
    (physical_twist_precompose_preserving_shores D i f₀.val hAxis hLeft hRight hLetter
      ρ τ u v rfl rfl t hτ)

theorem positive_oriented_preserves_cuff_length
    (i : Fin (pantsDimension g n)) (f : M.geometricAut)
    (d : Deck Γ) (hd : f.val (D.axis i).deck = d * (D.axis i).deck * d⁻¹)
    (x : X) :
    (C.chart (BorderedWP.move P _ B (p f⁻¹) x)).val.1 i = (C.chart x).val.1 i := by
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep x
  have hx : BorderedWP.toMarkedClass ρ = x := hρ
  rw [←hx,BorderedWP.move,B.on_representatives,C.actualLength,C.actualLength]
  change physicalLength (ρ.val.hom (f.val (D.axis i).deck)) =
    physicalLength (ρ.val.hom (D.axis i).deck)
  rw [hd,map_mul,map_mul,map_inv,physicalLength_conjugate]

end WP.V5.GenuineChildCut
