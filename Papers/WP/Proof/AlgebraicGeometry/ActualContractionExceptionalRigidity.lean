import Papers.WP.Proof.AlgebraicGeometry.ExceptionalProjectiveLineRigidity
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! The actual marked contraction has trivial automorphism kernel given its genuine attached exceptional line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.MarkedCurves

variable {E X : Scheme.{0}} {K : Type} [Field K]
  (c : E ⟶ X) (p : X ⟶ Spec (CommRingCat.of K))
  (t : Spec (CommRingCat.of K) ⟶ X) (ht : t ≫ p = 𝟙 _)

private abbrev P := projectiveLine K
private abbrev π := NonzeroProjectiveLine.lineStructureMorphism K

/-- The old rational marking is closed, so its complement is the unchanged open
on which the original automorphism kernel must already be the identity. -/
def actualContractionOldMarkComplement : X.Opens :=
  letI := isClosedImmersion_of_comp_eq_id p t ht
  ⟨(Set.range t)ᶜ, t.isClosedEmbedding.isClosed_range.isOpen_compl⟩

private theorem actualContraction_puncture_fixed {U : X.Opens} [IsIso (c ∣_ U)]
    (e : E ≅ E) (h : e.hom ≫ c = c) :
    (c ⁻¹ᵁ U).ι ≫ e.hom = (c ⁻¹ᵁ U).ι := by
  let V := c ⁻¹ᵁ U
  let j := V.ι
  let H := (isPullback_morphismRestrict c U).flip
  have he : (j ≫ e.hom) ≫ c = (c ∣_ U) ≫ U.ι := by
    rw [Category.assoc, h, morphismRestrict_ι]
  let r := H.lift (j ≫ e.hom) (c ∣_ U) he
  have hr : r ≫ (c ∣_ U) = c ∣_ U := H.lift_snd _ _ _
  have hR : r = 𝟙 _ := (cancel_mono (c ∣_ U)).mp (by rw [hr, Category.id_comp])
  have hx : r ≫ j = j ≫ e.hom := H.lift_fst _ _ _
  rw [hR, Category.id_comp] at hx
  exact hx.symm

private def actualContraction_exceptionalRestrictionIso
    {j : P (K := K) ⟶ E} (H : IsPullback j (π (K := K)) c t)
    (e : E ≅ E) (he : e.hom ≫ c = c) : P (K := K) ≅ P (K := K) := by
  have hei : e.inv ≫ c = c := by
    exact (cancel_epi e.hom).mp (by rw [← Category.assoc, e.hom_inv_id, Category.id_comp, he])
  let f := H.lift (j ≫ e.hom) π (by rw [Category.assoc, he]; exact H.w)
  let g := H.lift (j ≫ e.inv) π (by rw [Category.assoc, hei]; exact H.w)
  have hf : f ≫ j = j ≫ e.hom := H.lift_fst _ _ _
  have hg : g ≫ j = j ≫ e.inv := H.lift_fst _ _ _
  have hfp : f ≫ π = π := H.lift_snd _ _ _
  have hgp : g ≫ π = π := H.lift_snd _ _ _
  exact {
    hom := f
    inv := g
    hom_inv_id := H.hom_ext
      (by rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
        e.hom_inv_id, Category.comp_id, Category.id_comp])
      (by rw [Category.assoc, hgp, hfp, Category.id_comp])
    inv_hom_id := H.hom_ext
      (by rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc,
        e.inv_hom_id, Category.comp_id, Category.id_comp])
      (by rw [Category.assoc, hfp, hgp, Category.id_comp]) }

/-- A fixed rational point of the actual punctured branch closure remains
fixed by an over-base automorphism of the expanded scheme. -/
theorem actualContraction_branchAttachment_fixed [IsAlgClosed K]
    [LocallyOfFiniteType (c ≫ p)] [IsSeparated (c ≫ p)]
    {U : X.Opens} [IsIso (c ∣_ U)] (e : E ≅ E) (he : e.hom ≫ c = c)
    (a : Spec (CommRingCat.of K) ⟶ E) (ha : a ≫ c ≫ p = 𝟙 _)
    (hNear : a (IsLocalRing.closedPoint K) ∈ closure ((c ⁻¹ᵁ U : E.Opens) : Set E)) :
    a ≫ e.hom = a := by
  let V := c ⁻¹ᵁ U
  let q := c ≫ p
  have hq : e.hom ≫ q = q := by rw [← Category.assoc, he]
  let Z : Over (Spec (CommRingCat.of K)) := Over.mk q
  let e' : Z ⟶ Z := Over.homMk e.hom hq
  let r := (equalizer.ι e' (𝟙 Z)).left
  let : IsSeparated Z.hom := inferInstanceAs (IsSeparated (c ≫ p))
  let : IsClosedImmersion r := inferInstanceAs (IsClosedImmersion (equalizer.ι e' (𝟙 Z)).left)
  have hClosed : IsClosed (Set.range r) := r.isClosedEmbedding.isClosed_range
  let W : Over (Spec (CommRingCat.of K)) := Over.mk (V.ι ≫ q)
  let j : W ⟶ Z := Over.homMk V.ι rfl
  have hEq : j ≫ e' = j ≫ 𝟙 Z := by
    ext : 1
    change V.ι ≫ e.hom = V.ι ≫ 𝟙 E
    rw [Category.comp_id]
    exact actualContraction_puncture_fixed c e he
  let k := (equalizer.lift j hEq).left
  have hK : k ≫ r = V.ι := congrArg (fun g : W ⟶ Z => g.left) (equalizer.lift_ι j hEq)
  have hV : (V : Set E) ⊆ Set.range r := by
    intro x hx
    exact ⟨k ⟨x, hx⟩, congrArg (fun g : V.toScheme ⟶ E => g ⟨x, hx⟩) hK⟩
  obtain ⟨z, hz⟩ := hClosed.closure_subset_iff.mpr hV hNear
  have hp : e.hom (r z) = r z := by
    have hw := congrArg (fun g : equalizer e' (𝟙 Z) ⟶ Z => g.left z) (equalizer.condition e' (𝟙 Z))
    exact hw
  have hA : (a ≫ e.hom) ≫ q = 𝟙 _ := by
    rw [Category.assoc, hq]
    exact ha
  apply ext_of_apply_closedPoint_eq q hA ha
  change e.hom (a (IsLocalRing.closedPoint K)) = _
  rwa [hz] at hp

private theorem projectiveLine_chartPoint_ground (b : Bool) (r : K) :
    (Spec.map (CommRingCat.ofHom (Polynomial.aeval r : Polynomial K →ₐ[K] K).toRingHom) ≫
      NonzeroProjectiveLine.linePolynomialChart K b) ≫ π = 𝟙 _ := by
  rw [Category.assoc, NonzeroProjectiveLine.linePolynomialChart_ground,
    ← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (Polynomial.aeval r).commutes))

/-- A genuine Cartesian exceptional projective line with its actual two
surviving branch attachments gives a trivial marked automorphism kernel. -/
theorem actualContraction_rigid_of_exceptionalProjectiveLine [IsAlgClosed K] [IsReduced E]
    [LocallyOfFiniteType (c ≫ p)] [IsSeparated (c ≫ p)]
    [IsIso (c ∣_ actualContractionOldMarkComplement p t ht)]
    {j : P (K := K) ⟶ E} (H : IsPullback j (π (K := K)) c t)
    (r : K) (hr : r ≠ 0)
    (e : E ≅ E) (he : e.hom ≫ c = c)
    (hm : (affinePoint K r ≫ j) ≫ e.hom = affinePoint K r ≫ j)
    (h0 : (affinePoint K 0 ≫ j) (IsLocalRing.closedPoint K) ∈
      closure ((c ⁻¹ᵁ actualContractionOldMarkComplement p t ht : E.Opens) : Set E))
    (hInf : (infinityPoint K ≫ j) (IsLocalRing.closedPoint K) ∈
      closure ((c ⁻¹ᵁ actualContractionOldMarkComplement p t ht : E.Opens) : Set E)) :
    e = Iso.refl _ := by
  let U := actualContractionOldMarkComplement p t ht
  let V := c ⁻¹ᵁ U
  let e' := actualContraction_exceptionalRestrictionIso c t H e he
  have hE : e'.hom ≫ j = j ≫ e.hom := H.lift_fst _ _ _
  have hπ : e'.hom ≫ π = π := H.lift_snd _ _ _
  have hJ : j ≫ c ≫ p = π := by
    rw [← Category.assoc, H.w, Category.assoc, ht, Category.comp_id]
  let : IsClosedImmersion t := isClosedImmersion_of_comp_eq_id p t ht
  let : IsClosedImmersion j := MorphismProperty.of_isPullback (P := @IsClosedImmersion) H.flip inferInstance
  have hPoint (a : Spec (CommRingCat.of K) ⟶ P (K := K)) (ha : a ≫ π = 𝟙 _)
      (hAttach : (a ≫ j) (IsLocalRing.closedPoint K) ∈ closure (V : Set E)) :
      a ≫ e'.hom = a := by
    have hq : (a ≫ j) ≫ c ≫ p = 𝟙 _ := by rw [Category.assoc, hJ]; exact ha
    have hFix := actualContraction_branchAttachment_fixed c p e he (a ≫ j) hq hAttach
    apply (cancel_mono j).mp
    rw [Category.assoc, hE, ← Category.assoc, hFix]
  have hProjective : e' = Iso.refl _ := by
    apply projectiveLine_three_point_rigidity_of_nonzero_mark K e' hπ r hr
    · exact hPoint (affinePoint K 0) (projectiveLine_chartPoint_ground false 0) h0
    · apply (cancel_mono j).mp
      rw [Category.assoc, hE, ← Category.assoc, hm]
    · exact hPoint (infinityPoint K) (projectiveLine_chartPoint_ground true 0) hInf
  have hj : j ≫ e.hom = j := by
    symm
    simpa only [hProjective, Iso.refl_hom, Category.id_comp] using hE
  have hV : V.ι ≫ e.hom = V.ι := actualContraction_puncture_fixed c e he
  let i := coprod.desc V.ι j
  let il : V.toScheme ⟶ V.toScheme ⨿ P (K := K) := coprod.inl
  let ir : P (K := K) ⟶ V.toScheme ⨿ P (K := K) := coprod.inr
  let : Surjective i := ⟨by
    intro z
    by_cases hz : z ∈ V
    · refine ⟨il ⟨z, hz⟩, ?_⟩
      change (coprod.inl ≫ i) ⟨z, hz⟩ = z
      rw [coprod.inl_desc]
      rfl
    · have hzt : c z ∈ Set.range t := by
        change ¬ c z ∈ (Set.range t)ᶜ at hz
        exact not_not.mp hz
      obtain ⟨x, hx⟩ := hzt
      obtain ⟨y, hy, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := t) z x hx.symm
      let w := H.isoPullback.inv y
      refine ⟨ir w, ?_⟩
      change (coprod.inr ≫ i) w = z
      rw [coprod.inr_desc]
      change (H.isoPullback.inv ≫ j) y = z
      rwa [H.isoPullback_inv_fst]⟩
  apply Iso.ext
  apply ext_of_isDominant_of_isSeparated (c ≫ p) (ι := i)
  · rw [Iso.refl_hom, Category.id_comp, ← Category.assoc, he]
  · apply coprod.hom_ext
    · rw [← Category.assoc, ← Category.assoc, coprod.inl_desc, hV, Iso.refl_hom, Category.comp_id]
    · rw [← Category.assoc, ← Category.assoc, coprod.inr_desc, hj, Iso.refl_hom, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves
