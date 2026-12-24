import Papers.WP.Proof.AlgebraicGeometry.ActualCommonChartComplementIso
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSectionPoleChartChange

/-! A single marked Cartesian chart suffices to compare the global
projective schemes, since off the mark the projections are isomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem pulled_off {X Y Z : Scheme.{0}} (p : Z ⟶ X) (g : Y ⟶ X)
    (W : X.Opens) (V : Y.Opens) (h : V ≤ g ⁻¹ᵁ W)
    [IsIso (pullback.snd p W.ι)] :
    IsIso (pullback.snd (pullback.snd p g) V.ι) := by
  let k := g.resLE W V h
  have hk : k ≫ W.ι = V.ι ≫ g := Scheme.Hom.resLE_comp_ι _ _
  let _ : IsIso (pullback.snd p (k ≫ W.ι)) := by
    have h' : IsIso ((pullbackLeftPullbackSndIso p W.ι k).hom ≫
        pullback.snd p (k ≫ W.ι)) := by
      rw [pullbackLeftPullbackSndIso_hom_snd]
      infer_instance
    exact IsIso.of_isIso_comp_left (pullbackLeftPullbackSndIso p W.ι k).hom _
  have ht : IsIso (pullback.snd p (V.ι ≫ g)) := by rw [← hk]; infer_instance
  rw [← pullbackLeftPullbackSndIso_hom_snd]
  infer_instance

variable {S T X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    {σ : S ⟶ X} [IsClosedImmersion σ] {t : T ⟶ Y} [IsClosedImmersion t]
    {g : Y ⟶ X} {k : T ⟶ S} (H : IsPullback t k g σ)
    (B : X.affineOpens) (hB : σ ⁻¹ᵁ B.val = ⊤) (hC : IsAffineOpen (g ⁻¹ᵁ B.val))

private abbrev C : Y.affineOpens := ⟨g ⁻¹ᵁ B.val,hC⟩
private abbrev p := actualIdealDualRelativeProj_toBase σ.ker
private abbrev q := actualIdealDualRelativeProj_toBase t.ker
private abbrev i := colimit.ι (actualAffineIdealDualProjDiagram t.ker) (C B hC)
private abbrev j := colimit.ι (actualAffineIdealDualProjDiagram σ.ker) B
private abbrev v := actualAffineIdealDualProj_toBase t.ker (C B hC)

variable (P : ActualMarkedDualProjChange (σ.ker.ideal B) (t.ker.ideal (C B hC)) (g.app B.val).hom)

omit [IsClosedImmersion σ] [IsClosedImmersion t] [IsLocallyNoetherian Y]
  [IsAffineHom (pullback.diagonal (terminal.from Y))] in
private theorem chart :
    IsPullback (P.hom ≫ j (σ := σ) B) (v (t := t) B hC) (p (σ := σ))
      ((C B hC).property.fromSpec ≫ g) := by
  have h := P.square.paste_horiz (actualIdealDualRelativeProj_chart_isPullback σ.ker B)
  have he : Spec.map (CommRingCat.ofHom (g.app B.val).hom) ≫ B.property.fromSpec =
      (C B hC).property.fromSpec ≫ g := by
    change Spec.map (g.app B.val) ≫ B.property.fromSpec = _
    rw [g.app_eq_appLE]
    exact IsAffineOpen.SpecMap_appLE_fromSpec g B.property hC le_rfl
  rw [he] at h
  exact h

include H hB

set_option maxHeartbeats 2600000 in
-- Compare the two actual projectivizations using the same affine chart and support complement.
/-- The marked projection on the new scheme identifies with the literal
pullback of the old one, with its prescribed map on the original chart. -/
theorem actualMarkedDualProj_globalChange :
    ∃ f : actualIdealDualRelativeProj t.ker ⟶ actualIdealDualRelativeProj σ.ker,
      IsPullback f (q (t := t)) (p (σ := σ)) g ∧
        i (t := t) B hC ≫ f = P.hom ≫ j (σ := σ) B := by
  let A := p (σ := σ)
  let D := q (t := t)
  let W := markingSupportComplement σ.ker
  let V := markingSupportComplement t.ker
  have hv : V ≤ g ⁻¹ᵁ W := by
    intro y hy
    change g y ∉ (σ.ker.support : Set X)
    change y ∉ (t.ker.support : Set Y) at hy
    rw [Scheme.Hom.support_ker, σ.isClosedEmbedding.isClosed_range.closure_eq]
    rw [Scheme.Hom.support_ker, t.isClosedEmbedding.isClosed_range.closure_eq] at hy
    rintro ⟨x,hx⟩
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback H y x hx.symm
    exact hy ⟨z,hz⟩
  have h : ⊤ ≤ (C B hC).val ⊔ V := by
    intro y _
    by_cases hy : y ∈ Set.range t
    · obtain ⟨z,rfl⟩ := hy
      left
      change g (t z) ∈ B.val
      rw [← Scheme.Hom.comp_apply,H.w,Scheme.Hom.comp_apply]
      exact show k z ∈ σ ⁻¹ᵁ B.val by rw [hB]; exact trivial
    · right
      change y ∉ (t.ker.support : Set Y)
      rw [Scheme.Hom.support_ker, t.isClosedEmbedding.isClosed_range.closure_eq]
      exact hy
  let _ : IsIso (pullback.snd A W.ι) := actualIdealDualRelativeProj_offSupport_isIso σ.ker
  let _ : IsIso (pullback.snd D V.ι) := actualIdealDualRelativeProj_offSupport_isIso t.ker
  let _ : IsIso (pullback.snd (pullback.snd A g) V.ι) := pulled_off A g W V hv
  let H₁ := actualIdealDualRelativeProj_chart_isPullback t.ker (C B hC)
  let H₂ := chart B hC P
  let a := P.hom ≫ j (σ := σ) B
  let b := v (t := t) B hC
  let d := (C B hC).property.fromSpec
  let u := pullback.lift a (b ≫ d) (H₂.w.trans (Category.assoc _ _ _).symm)
  have hu : IsPullback u b (pullback.snd A g) d := by
    apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback A g)
    rw [pullback.lift_fst]
    exact H₂
  obtain ⟨e,he,he'⟩ := actualCommonChartComplementIso H₁ hu V h
  refine ⟨e.hom ≫ pullback.fst A g,
    IsPullback.of_iso_pullback ⟨?_⟩ e rfl he, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  · rw [← Category.assoc, he', pullback.lift_fst]

end WP.AlgebraicGeometry.MarkedCurves
