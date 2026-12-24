import Papers.WP.Proof.AlgebraicGeometry.TwoOpenPushoutOverlap
import Papers.WP.Proof.AlgebraicGeometry.CartesianSquareOpenCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinFlatLift

/-! Gluing flat lifts of a curve on a pair of affine opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue

variable {Z X Y T S : Scheme.{0}} {U V : Z.Opens}

theorem hom_ext (hcov : U ⊔ V = ⊤) {f g : Z ⟶ X}
    (hU : U.ι ≫ f = U.ι ≫ g) (hV : V.ι ≫ f = V.ι ≫ g) : f = g := by
  let O : Bool → Z.Opens := fun j => if j then V else U
  have hO : IsOpenCover O := IsOpenCover.mk (by simpa [iSup_bool_eq, O, sup_comm] using hcov)
  apply (Z.openCoverOfIsOpenCover O hO).hom_ext
  intro j
  change Bool at j
  cases j
  · exact hU
  · exact hV

theorem glue (hcov : U ⊔ V = ⊤) (a : U.toScheme ⟶ X) (b : V.toScheme ⟶ X)
    (h : Z.homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫ a =
      Z.homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫ b) :
    ∃ i : Z ⟶ X, U.ι ≫ i = a ∧ V.ι ≫ i = b := by
  have hMixed : pullback.fst U.ι V.ι ≫ a = pullback.snd U.ι V.ι ≫ b := by
    let J := isPullback_opens_inf U V
    apply (cancel_epi J.isoPullback.hom).mp
    rw [J.isoPullback_hom_fst_assoc, J.isoPullback_hom_snd_assoc]
    exact h
  let O : Bool → Z.Opens := fun j => if j then V else U
  have hO : IsOpenCover O := IsOpenCover.mk (by simpa [iSup_bool_eq, O, sup_comm] using hcov)
  let C := Z.openCoverOfIsOpenCover O hO
  let t : ∀ j : Bool, (O j).toScheme ⟶ X | false => a | true => b
  have ht (i j : Bool) : pullback.fst (C.f i) (C.f j) ≫ t i =
      pullback.snd (C.f i) (C.f j) ≫ t j := by
    cases i <;> cases j
    · exact congrArg (· ≫ a) ((cancel_mono U.ι).mp pullback.condition)
    · exact hMixed
    · change pullback.fst V.ι U.ι ≫ b = pullback.snd V.ι U.ι ≫ a
      apply (cancel_epi (pullbackSymmetry U.ι V.ι).hom).mp
      rw [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
      exact hMixed.symm
    · exact congrArg (· ≫ b) ((cancel_mono V.ι).mp pullback.condition)
  exact ⟨C.glueMorphisms t ht, C.ι_glueMorphisms t ht false, C.ι_glueMorphisms t ht true⟩

theorem chart_pullback {A B : Scheme.{0}}
    (hcov : U ⊔ V = ⊤)
    {i : A ⟶ X} {k : B ⟶ X} [IsOpenImmersion i] [IsOpenImmersion k]
    {a : U.toScheme ⟶ A} {b : V.toScheme ⟶ B} {f : Z ⟶ X}
    (ha : U.ι ≫ f = a ≫ i) (hb : V.ι ≫ f = b ≫ k)
    (hov : b ⁻¹ᵁ (k ⁻¹ᵁ i.opensRange) = V.ι ⁻¹ᵁ U) :
    IsPullback a U.ι i f := by
  apply IsOpenImmersion.isPullback _ _ _ _ ha
  rw [Scheme.Opens.opensRange_ι]
  ext z
  constructor
  · intro hz
    have h : z ∈ U ⊔ V := hcov.symm ▸ Opens.mem_top z
    rcases h with h | h
    · exact h
    change (⟨z, h⟩ : V.toScheme) ∈ V.ι ⁻¹ᵁ U
    rw [← hov, ← Scheme.Hom.comp_preimage, ← hb]
    exact hz
  intro hz
  change (⟨z, hz⟩ : U.toScheme) ∈ (U.ι ≫ f) ⁻¹ᵁ i.opensRange
  rw [ha]
  exact ⟨a ⟨z, hz⟩, rfl⟩

theorem restrict_square {j : Y ⟶ X} {a : U.toScheme ⟶ Y} {f : Z ⟶ X}
    {p : X ⟶ S} {q : Z ⟶ T} {u : T ⟶ S}
    (ha : IsPullback a U.ι j f) (h : IsPullback a (U.ι ≫ q) (j ≫ p) u) :
    IsPullback (pullback.snd f j) (pullback.fst f j ≫ q) (j ≫ p) u := by
  let e := ha.flip.isoPullback
  exact h.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom, Category.comp_id]; exact ha.flip.isoPullback_hom_snd.symm)
    (by rw [Iso.refl_hom, Category.comp_id]; exact (ha.flip.isoPullback_hom_fst_assoc q).symm)
    (by simp) (by simp)

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue
