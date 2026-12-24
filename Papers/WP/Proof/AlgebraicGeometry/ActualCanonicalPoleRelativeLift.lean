import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalPoleMarkedLift
import Papers.WP.Proof.AlgebraicGeometry.ActualLiftOverComplementIso
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSectionIdealFaithful

/-! Global marked comparison with the relative Proj of the actual retained
ideal. The comparison includes the explicit chart formulas on the pole open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualMarkSimplePole

variable {S X Y : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (σ : S ⟶ X) [IsClosedImmersion σ] (c : X ⟶ Y) [IsClosedImmersion (σ ≫ c)]

private abbrev J := (σ ≫ c).ker
private abbrev line (B : Y.affineOpens) :=
  IdealDualCoefficientCokernel ((J σ c).ideal B) ≃ₗ[Γ(Y, B.val) ⧸ (J σ c).ideal B]
    Γ(Y, B.val) ⧸ (J σ c).ideal B

/-- An actual lift to the relative ideal-dual Proj, retaining all scheme-level
identities and the two explicit affine line coordinates. -/
structure ActualMarkedIdealDualLift where
  B : Y.affineOpens
  covers : (σ ≫ c) ⁻¹ᵁ B.val = ⊤
  pole : ActualMarkSimplePole σ (c ⁻¹ᵁ B.val)
  coords : DualCoordinates c B pole
  localMap : (c ⁻¹ᵁ B.val).toScheme ⟶ actualAffineIdealDualProj (J σ c) B
  chart : X.homOfLE pole.inside ≫ localMap = coords.chartMap
  off : X.homOfLE (show (c ⁻¹ᵁ B.val) ⊓ actualSectionComplement σ ≤ c ⁻¹ᵁ B.val
      from inf_le_left) ≫ localMap = coords.offMap
  hom : X ⟶ actualIdealDualRelativeProj (J σ c)
  restrict : (c ⁻¹ᵁ B.val).ι ≫ hom =
    localMap ≫ colimit.ι (actualAffineIdealDualProjDiagram (J σ c)) B
  contracts : hom ≫ actualIdealDualRelativeProj_toBase (J σ c) = c
  marked : ∀ {M : Type} (U : M → Y.affineOpens) (hU : ∀ x : S, ∃ i, (σ ≫ c) x ∈ (U i).val)
    (E : ∀ i, line σ c (U i)), σ ≫ hom = actualClosedMarkGlobalLift (σ ≫ c) U hU E

set_option maxHeartbeats 2300000 in
-- The chart lift and its global extension must be compared on the same scheme-theoretic mark.
/-- The actual pole coordinates determine an everywhere-defined comparison,
independently of the cover used to define the canonical marking. -/
theorem actualMarkedIdealDualLift_of_coordinates
    (B : Y.affineOpens) (hB : (σ ≫ c) ⁻¹ᵁ B.val = ⊤)
    (s : ActualMarkSimplePole σ (c ⁻¹ᵁ B.val)) (P : DualCoordinates c B s) :
    Nonempty (ActualMarkedIdealDualLift σ c) := by
  obtain ⟨u,hu,hu'⟩ := P.exists_projectiveLift
  obtain ⟨a,ha,ha'⟩ := actualIdealDualRelativeProj_extend_affineLift c (σ ≫ c)
    B hB u (P.lift_over hu hu')
  refine ⟨B,hB,s,P,u,hu,hu',a,ha',ha,?_⟩
  intro M U hU E
  let D := (σ ≫ c) ⁻¹ᵁ B.val
  let _ : IsIso D.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top D.ι
    (by rw [show D = ⊤ from hB]; simp)
  let k := σ.resLE (c ⁻¹ᵁ B.val) D le_rfl
  have hk : k ≫ (c ⁻¹ᵁ B.val).ι = D.ι ≫ σ := Scheme.Hom.resLE_comp_ι _ _
  apply (cancel_epi D.ι).mp
  rw [← Category.assoc, ← hk, Category.assoc, ha', ← Category.assoc, P.lift_mark hu,
    actualClosedMarkGlobalLift_restrict (σ ≫ c) U hU E B P.e]

variable [IsAffine S] [IsLocallyNoetherian S] (q : Y ⟶ S) [IsProper q] [Flat q]
    [GeometricallyConnected q] [GeometricallyReduced q]

set_option maxHeartbeats 2000000 in
-- Combine faithful multiplication, the whole ideal-dual presentation and gluing.
/-- Over a nodal affine-base family the two normalized identities and the
primitive residue already produce the actual global marked comparison. -/
theorem actualMarkedIdealDualLift_of_nodal (hσ : (σ ≫ c) ≫ q = 𝟙 _)
    (hNodal : HasActualNodalFieldFibres q)
    (B : Y.affineOpens) (hB : (σ ≫ c) ⁻¹ᵁ B.val = ⊤)
    (s : ActualMarkSimplePole σ (c ⁻¹ᵁ B.val))
    (τ : Module.Dual Γ(Y, B.val) ((J σ c).ideal B)) (e : line σ c B)
    (hu : IsUnit (e (idealDualCanonicalQuotient ((J σ c).ideal B) τ)))
    (h₁ : ∀ x, s.t * onChart c B s (τ x) = onChart c B s x.val * (1 + s.t * s.a))
    (h₂ : ∀ x, offMark (σ := σ) c B (τ x) = offMark (σ := σ) c B x.val * s.f) :
    Nonempty (ActualMarkedIdealDualLift σ c) := by
  have hi := actualNodalSectionIdeal_coefficient_injective q (σ ≫ c) hσ hNodal B
  obtain ⟨P⟩ := dualCoordinates_exists c B s τ e hu hi h₁ h₂
  exact actualMarkedIdealDualLift_of_coordinates σ c B hB s P

end WP.AlgebraicGeometry.MarkedCurves
