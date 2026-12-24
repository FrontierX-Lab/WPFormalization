import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenComparisonGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualRelativeProjSupportComplement

/-! Extend an actual lift across the locus where the target projection is
an isomorphism. In particular this applies to the retained section ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y Z S : Scheme.{0}} (c : X ⟶ Y) (q : Z ⟶ Y)
    (B V : Y.Opens) [IsIso (pullback.snd q V.ι)]

private theorem same_over {T : Scheme.{0}} (v : T ⟶ V.toScheme)
    (a b : T ⟶ Z) (ha : a ≫ q = v ≫ V.ι) (hb : b ≫ q = v ≫ V.ι) :
    a = b := by
  have h : pullback.lift a v ha = pullback.lift b v hb := by
    apply (cancel_mono (pullback.snd q V.ι)).mp
    rw [pullback.lift_snd,pullback.lift_snd]
  have h' := congrArg (· ≫ pullback.fst q V.ι) h
  rwa [pullback.lift_fst,pullback.lift_fst] at h'

set_option maxHeartbeats 1500000 in
-- The construction glues the original morphisms on the preimages of the two opens.
/-- A lift on one open extends to the whole source if the projection is
invertible over the complementary open of the given cover. -/
theorem actualLiftOverComplementIso (h : ⊤ ≤ B ⊔ V)
    (u : (c ⁻¹ᵁ B).toScheme ⟶ Z) (hu : u ≫ q = (c ⁻¹ᵁ B).ι ≫ c) :
    ∃ a : X ⟶ Z, a ≫ q = c ∧ (c ⁻¹ᵁ B).ι ≫ a = u := by
  let U := c ⁻¹ᵁ B
  let W := c ⁻¹ᵁ V
  let D := U ⊓ W
  let j := (⊤ : X.Opens).ι
  let _ : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top j (by simp [j])
  let v := c.resLE V W le_rfl
  let k := v ≫ inv (pullback.snd q V.ι) ≫ pullback.fst q V.ι
  have hk : k ≫ q = W.ι ≫ c := by
    rw [Category.assoc, Category.assoc, pullback.condition,
      IsIso.inv_hom_id_assoc, Scheme.Hom.resLE_comp_ι]
  let i : D ≤ U := inf_le_left
  let i' : D ≤ W := inf_le_right
  have he : X.homOfLE i ≫ u = X.homOfLE i' ≫ k := by
    apply same_over q V (c.resLE V D i')
    · rw [Category.assoc, hu, Scheme.homOfLE_ι_assoc, Scheme.Hom.resLE_comp_ι]
    · rw [Category.assoc, hk, Scheme.homOfLE_ι_assoc, Scheme.Hom.resLE_comp_ι]
  have hW : ⊤ ≤ U ⊔ W := fun x _ => h (show c x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨w,hw,hw'⟩ := actualTwoOpenComparison_glue le_top le_top hW u k he
  have hwq : w ≫ q = j ≫ c := by
    apply actualTwoOpenComparison_ext le_top le_top hW
    · rw [← Category.assoc, hw, hu, Scheme.homOfLE_ι_assoc]
    · rw [← Category.assoc, hw', hk, Scheme.homOfLE_ι_assoc]
  refine ⟨inv j ≫ w, ?_, ?_⟩
  · rw [Category.assoc, hwq, IsIso.inv_hom_id_assoc]
  · have hj : U.ι = X.homOfLE (show U ≤ ⊤ from le_top) ≫ j := (X.homOfLE_ι _).symm
    change U.ι ≫ inv j ≫ w = u
    rw [hj, Category.assoc, IsIso.hom_inv_id_assoc, hw]

variable [IsLocallyNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (σ : S ⟶ Y) [IsClosedImmersion σ]

/-- A projective lift over a single affine chart containing the entire section
extends to an actual lift to the original relative Proj. -/
theorem actualIdealDualRelativeProj_extend_affineLift (B : Y.affineOpens)
    (hB : σ ⁻¹ᵁ B.val = ⊤) (u : (c ⁻¹ᵁ B.val).toScheme ⟶ actualAffineIdealDualProj σ.ker B)
    (hu : u ≫ actualAffineIdealDualProj_toBase σ.ker B ≫ B.property.fromSpec =
      (c ⁻¹ᵁ B.val).ι ≫ c) :
    ∃ a : X ⟶ actualIdealDualRelativeProj σ.ker,
      a ≫ actualIdealDualRelativeProj_toBase σ.ker = c ∧
        (c ⁻¹ᵁ B.val).ι ≫ a = u ≫ colimit.ι (actualAffineIdealDualProjDiagram σ.ker) B := by
  let V := markingSupportComplement σ.ker
  let _ : IsIso (pullback.snd (actualIdealDualRelativeProj_toBase σ.ker) V.ι) :=
    actualIdealDualRelativeProj_offSupport_isIso σ.ker
  refine actualLiftOverComplementIso c _ _ V ?_ _ ?_
  · intro y _
    by_cases hy : y ∈ Set.range σ
    · obtain ⟨x,rfl⟩ := hy
      exact Or.inl (show x ∈ σ ⁻¹ᵁ B.val by rw [hB]; exact trivial)
    · right
      change y ∉ (σ.ker.support : Set Y)
      rw [Scheme.Hom.support_ker, σ.isClosedEmbedding.isClosed_range.closure_eq]
      exact hy
  · rw [Category.assoc, (actualIdealDualRelativeProj_chart_isPullback σ.ker B).w]
    exact hu

end WP.AlgebraicGeometry.MarkedCurves
