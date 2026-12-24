import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLiftCoefficientOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualSymmetricProjRatioEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePolePuncturedChart

/-! The finite lift is an actual isomorphism on the full coefficient chart,
including the punctured exceptional component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.AlgebraicGeometry.ActualProjRatio

namespace WP.AlgebraicGeometry.MarkedCurves.ActualMarkedIdealDualLift

variable {S X Y : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    {σ : S ⟶ X} [IsClosedImmersion σ] {c : X ⟶ Y} [IsClosedImmersion (σ ≫ c)]
    (L : ActualMarkedIdealDualLift σ c)

private abbrev W := c ⁻¹ᵁ L.B.val
private abbrev V := W L ⊓ actualSectionComplement σ
private abbrev J := (σ ≫ c).ker.ideal L.B
private abbrev P := actualIdealDualRelativeProj (σ ≫ c).ker
private abbrev π := actualIdealDualRelativeProj_toBase (σ ≫ c).ker
private abbrev i := colimit.ι (actualAffineIdealDualProjDiagram (σ ≫ c).ker) L.B
private abbrev O := actualEvaluationOpen (A := Γ(Y, L.B.val))
  (idealDualCoefficientInclusion (J L) 1)

private theorem chart_open : IsOpenImmersion (i L) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (actualIdealDualRelativeProj_chart_isPullback (σ ≫ c).ker L.B).flip inferInstance

private abbrev α := idealDualCoefficientInclusion (J L) 1
private abbrev j := ι (A := Γ(Y, L.B.val)) (α L) ≫ i L

private theorem j_open : IsOpenImmersion (j L) := by
  let _ := chart_open L
  unfold j
  infer_instance

private theorem j_range : letI := j_open L
    (j L).opensRange = L.coefficientOpen := by
  let _ := chart_open L
  dsimp only [j]
  rw [Scheme.Hom.opensRange_comp, chart_range]
  rfl

/-- The coefficient subchart is genuinely affine. -/
theorem affine_coefficientOpen : IsAffineOpen L.coefficientOpen := by
  let _ := j_open L
  rw [← j_range L]
  exact isAffineOpen_opensRange _

private theorem iso_on {D E T : Scheme.{0}} (f : D ⟶ E) (U : E.Opens) (V : D.Opens)
    (e : V.toScheme ⟶ T) [IsIso e] (b : T ⟶ E) [IsOpenImmersion b]
    (he : V.ι ≫ f = e ≫ b) (hb : b.opensRange = U) (hv : f ⁻¹ᵁ U = V) :
    IsIso (f ∣_ U) := by
  subst V
  let a := f ∣_ U
  have h : a ≫ U.ι = e ≫ b := (morphismRestrict_ι f U).trans he
  let _ : IsOpenImmersion (a ≫ U.ι) := by rw [h]; infer_instance
  let _ : IsOpenImmersion a := IsOpenImmersion.of_comp a U.ι
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top a
  apply top_unique
  intro x _
  have hx : U.ι x ∈ b.opensRange := by rw [hb]; exact x.property
  obtain ⟨y,hy⟩ := hx
  obtain ⟨z,hz⟩ := e.homeomorph.surjective y
  refine ⟨z,U.ι.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, show e z = y from hz]
  exact hy

set_option maxHeartbeats 3200000 in
-- Identify the whole affine ring, using the relation for each original retained equation.
/-- The punctured chart of a finite marked lift is identified with the
full affine coefficient chart once the contraction preserves functions. -/
theorem coefficientOpen_iso [IsFinite L.hom] [IsIso (c.app L.B.val)] :
    IsIso (L.hom ∣_ L.coefficientOpen) := by
  let _ := j_open L
  let C := Chart (A := Γ(Y, L.B.val)) (α L)
  let p := coeff (A := Γ(Y, L.B.val)) (α L)
  let u := ratio (A := Γ(Y, L.B.val)) (α L) L.coords.τ
  have hV : IsAffineOpen (V L) := by
    rw [show V L = L.hom ⁻¹ᵁ L.coefficientOpen from L.preimage_coefficientOpen.symm]
    exact L.affine_coefficientOpen.preimage L.hom
  have hα : L.coords.off (α L) = 1 := by rw [α,L.coords.off_coeff,map_one]
  obtain ⟨q,hq,hp,he⟩ := evaluation (α L) _ L.coords.off L.coords.off_span hα
  have hb : Function.Bijective q := by
    refine L.pole.punctured_bijective c L.B p u q hp
      ((hq L.coords.τ).trans L.coords.off_pole) ?_ ?_
    · intro R hr hu
      apply generated_dual _ L.coords.τ L.coords.e L.coords.unit (α L) R hr _ hu
      rw [ratio_self]
      exact R.one_mem
    · intro x
      exact ⟨L.coords.τ x,(dual_relation _ L.coords.τ (α L) x).trans
        (by rw [ratio_self,mul_one])⟩
  let _ : IsIso (CommRingCat.ofHom q) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  let _ : IsIso (V L).toSpecΓ := inferInstanceAs (IsIso hV.isoSpec.hom)
  let e : (V L).toScheme ⟶ Spec (CommRingCat.of C) :=
    (V L).toSpecΓ ≫ Spec.map (CommRingCat.ofHom q)
  let _ : IsIso e := by unfold e; infer_instance
  refine iso_on L.hom L.coefficientOpen (V L) e (j L) ?_ L.j_range L.preimage_coefficientOpen
  let k : V L ≤ W L := inf_le_left
  rw [← X.homOfLE_ι k, Category.assoc,L.restrict,← Category.assoc,L.off,
    ActualMarkSimplePole.DualCoordinates.offMap,he]
  simp only [e,j,Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves.ActualMarkedIdealDualLift
