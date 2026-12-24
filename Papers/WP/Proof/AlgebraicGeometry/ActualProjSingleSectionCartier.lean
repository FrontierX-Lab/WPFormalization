import Papers.WP.Proof.AlgebraicGeometry.ActualProjSingleSectionKernel
import Papers.WP.Proof.AlgebraicGeometry.ActualProjSurjectiveGradedClosedImmersion
import Papers.WP.Proof.AlgebraicGeometry.ActualProjSurjectiveRange
import Papers.WP.Proof.Geometry.Node.OriginalMarkedIdealSheaf

/-! The actual Proj quotient by a regular homogeneous section carries
the regular principal chart equations of its own ideal sheaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open WP.Geometry.OriginalMarkedCartier

namespace WP.AlgebraicGeometry

universe u

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- The original closed immersion cut out by the one-term homogeneous ideal. -/
abbrev actualProjSingleSectionInclusion {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) :=
  actualProjMapOfSurjective (actualProjSingleSectionMk hf) Ideal.Quotient.mk_surjective

/-- The closed immersion has the exact point support of the chosen
section, independently of its regularity. -/
theorem actualProjSingleSection_mem_range_iff {f : A} {d : ℕ} (hf : f ∈ 𝒜 d)
    (x : Proj 𝒜) :
    x ∈ Set.range (actualProjSingleSectionInclusion hf) ↔ x ∉ Proj.basicOpen 𝒜 f := by
  let I := actualProjSingleSectionIdeal hf
  let q := actualProjSingleSectionMk hf
  have hKer : RingHom.ker q = I.toIdeal := Ideal.mk_ker
  change x ∈ Set.range (actualProjMapOfSurjective q Ideal.Quotient.mk_surjective) ↔ _
  rw [actualProjMapOfSurjective_mem_range_iff q Ideal.Quotient.mk_surjective x, hKer,
    actualProjSingleSectionIdeal_toIdeal, Ideal.span_singleton_le_iff_mem, Proj.mem_basicOpen,
    not_not]
  rfl

private theorem regular_ringEquiv_symm {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {r : S} (h : IsRegular r) : IsRegular (e.symm r) := by
  have hLeft : IsLeftRegular (e.symm r) := by
    intro a b hab
    apply e.injective
    apply h.left
    simpa only [map_mul, RingEquiv.apply_symm_apply] using congrArg e hab
  exact ⟨hLeft, hLeft.right_of_commute (fun _ => Commute.all _ _)⟩

/-- Pulling the ideal of the original projective quotient back by the
literal `Proj.awayι` gives the principal ideal of its degree-zero equation. -/
theorem actualProjSingleSection_ker_comap_away {f g : A} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d) (hd : 0 < d) :
    let R := CommRingCat.of (Away 𝒜 g)
    let j := Proj.awayι 𝒜 g hg hd
    ((actualProjSingleSectionInclusion hf).ker.comap j).ideal
        ⟨⊤, isAffineOpen_top (Spec R)⟩ =
      Ideal.span {(Scheme.ΓSpecIso R).inv (actualProjDegreeZeroEquation hf hg)} := by
  let I := actualProjSingleSectionIdeal hf
  let G := actualHomogeneousQuotientGrade 𝒜 I
  let q := actualProjSingleSectionMk hf
  let i := actualProjSingleSectionInclusion hf
  let R := CommRingCat.of (Away 𝒜 g)
  let j := Proj.awayι 𝒜 g hg hd
  let j' := Proj.awayι G (q g) (q.2 hg) hd
  let a := Spec.map (CommRingCat.ofHom (Away.map q g))
  let : IsClosedImmersion i :=
    actualProjMapOfSurjective_isClosedImmersion q Ideal.Quotient.mk_surjective
  have H : IsPullback a j' j i := by
    apply IsOpenImmersion.isPullback
    · exact Proj.awayι_comp_map q _ hd g hg
    · change (Proj.map q _) ⁻¹ᵁ j.opensRange = j'.opensRange
      rw [Proj.opensRange_awayι, Proj.map_preimage_basicOpen, Proj.opensRange_awayι]
  have hKer : i.ker.comap j = a.ker := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
      ← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
  change (i.ker.comap j).ideal ⟨⊤, isAffineOpen_top (Spec R)⟩ = _
  rw [hKer, specMap_kernel_top]
  change (RingHom.ker (Away.map q g)).comap (Scheme.ΓSpecIso R).hom.hom = _
  rw [actualProjSingleSection_away_ker hf hg]
  exact span_comap_equiv (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
    (actualProjDegreeZeroEquation hf hg)

/-- The affine basic open of the original projective chart. -/
def actualProjSingleSectionAffineOpen {g : A} {d : ℕ} (hg : g ∈ 𝒜 d) (hd : 0 < d) :
    (Proj 𝒜).affineOpens :=
  ⟨Proj.basicOpen 𝒜 g, Proj.isAffineOpen_basicOpen 𝒜 g hg hd⟩

/-- The actual ideal sheaf has a regular principal equation on the open
of the original Proj represented by this same chart. -/
theorem actualProjSingleSection_cartier_basicOpen {f g : A} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d) (hd : 0 < d) (hRegular : IsRegular f) :
    let U := actualProjSingleSectionAffineOpen hg hd
    ∃ r : Γ(Proj 𝒜, U),
      (actualProjSingleSectionInclusion hf).ker.ideal U = Ideal.span {r} ∧ IsRegular r := by
  let R := CommRingCat.of (Away 𝒜 g)
  let j := Proj.awayι 𝒜 g hg hd
  let W : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top (Spec R)⟩
  let U : (Proj 𝒜).affineOpens := ⟨j ''ᵁ W, W.2.image_of_isOpenImmersion j⟩
  let e := (j.appIso W.val).commRingCatIsoToRingEquiv
  let c := (Scheme.ΓSpecIso R).inv (actualProjDegreeZeroEquation hf hg)
  let I := (actualProjSingleSectionInclusion hf).ker
  have hTop : (I.ideal U).comap e.symm.toRingHom = Ideal.span {c} := by
    change (I.ideal U).comap (j.appIso W.val).inv.hom = _
    rw [← Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I j W]
    exact actualProjSingleSection_ker_comap_away hf hg hd
  have hI : I.ideal U = Ideal.span {e.symm c} := by
    have h := congrArg (Ideal.comap e.toRingHom) hTop
    have he : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
      RingHom.ext e.symm_apply_apply
    rw [Ideal.comap_comap, he, Ideal.comap_id, span_comap_equiv] at h
    exact h
  have hReg : IsRegular (e.symm c) :=
    regular_ringEquiv_symm e <|
      regular_ringEquiv_symm (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv <|
        actualProjDegreeZeroEquation_isRegular hf hg hRegular
  have hU : U = actualProjSingleSectionAffineOpen hg hd := by
    apply Subtype.ext
    change j ''ᵁ (⊤ : (Spec R).Opens) = Proj.basicOpen 𝒜 g
    rw [Scheme.Hom.image_top_eq_opensRange, Proj.opensRange_awayι]
  have hResult : ∃ r : Γ(Proj 𝒜, U), I.ideal U = Ideal.span {r} ∧ IsRegular r :=
    ⟨e.symm c, hI, hReg⟩
  exact hU ▸ hResult

/-- A basepoint-free degree gives genuine effective Cartier equations
for the ideal sheaf of this actual Proj quotient at every point. -/
theorem actualProjSingleSection_cartier_charts {f : A} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hd : 0 < d) (hRegular : IsRegular f)
    (hBasepointFree : ∀ x : Proj 𝒜, ∃ g : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (g : A)) :
    ∀ x : Proj 𝒜, ∃ (U : (Proj 𝒜).affineOpens) (r : Γ(Proj 𝒜, U)),
      x ∈ U.val ∧ (actualProjSingleSectionInclusion hf).ker.ideal U = Ideal.span {r} ∧
        r ∈ nonZeroDivisorsRight Γ(Proj 𝒜, U) := by
  intro x
  obtain ⟨g, hx⟩ := hBasepointFree x
  obtain ⟨r, hI, hr⟩ := actualProjSingleSection_cartier_basicOpen hf g.property hd hRegular
  exact ⟨actualProjSingleSectionAffineOpen g.property hd, r, hx, hI,
    isRightRegular_iff_mem_nonZeroDivisorsRight.mp hr.right⟩

/-- Transport actual regular principal ideal equations through a scheme
isomorphism, retaining the actual kernel of the composite immersion. -/
theorem actualCartierCharts_comp_iso {Z X Y : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (e : X ≅ Y)
    (h : ∀ x : X, ∃ (V : X.affineOpens) (a : Γ(X, V)),
      x ∈ V.val ∧ i.ker.ideal V = Ideal.span {a} ∧ a ∈ nonZeroDivisorsRight Γ(X, V)) :
    ∀ y : Y, ∃ (U : Y.affineOpens) (r : Γ(Y, U)),
      y ∈ U.val ∧ (i ≫ e.hom).ker.ideal U = Ideal.span {r} ∧
        r ∈ nonZeroDivisorsRight Γ(Y, U) := by
  have H : IsPullback i (𝟙 Z) e.hom (i ≫ e.hom) :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  let : IsClosedImmersion (i ≫ e.hom) := inferInstance
  let I := (i ≫ e.hom).ker
  have hKer : I.comap e.hom = i.ker := by
    calc
      I.comap e.hom = (pullback.fst e.hom (i ≫ e.hom)).ker :=
        (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (i ≫ e.hom) e.hom).symm
      _ = (H.isoPullback.hom ≫ pullback.fst e.hom (i ≫ e.hom)).ker :=
        (Scheme.Hom.ker_comp_of_isIso H.isoPullback.hom (pullback.fst e.hom (i ≫ e.hom))).symm
      _ = i.ker := congrArg (fun f : Z ⟶ X => f.ker) H.isoPullback_hom_fst
  intro y
  let x := e.inv y
  have hxy : e.hom x = y := e.schemeIsoToHomeo.apply_symm_apply y
  obtain ⟨V, a, hx, ha, hReg⟩ := h x
  let U : Y.affineOpens := ⟨e.hom ''ᵁ V, V.2.image_of_isOpenImmersion e.hom⟩
  let E := (e.hom.appIso V.val).commRingCatIsoToRingEquiv
  let r := E.symm a
  have hU : y ∈ U.val := ⟨x, hx, hxy⟩
  have hTop : (I.ideal U).comap E.symm.toRingHom = Ideal.span {a} := by
    change (I.ideal U).comap (e.hom.appIso V.val).inv.hom = _
    rw [← Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I e.hom V, hKer]
    exact ha
  have hI : I.ideal U = Ideal.span {r} := by
    have ht := congrArg (Ideal.comap E.toRingHom) hTop
    have he : E.symm.toRingHom.comp E.toRingHom = RingHom.id _ :=
      RingHom.ext E.symm_apply_apply
    rw [Ideal.comap_comap, he, Ideal.comap_id, span_comap_equiv] at ht
    exact ht
  have haRegRight := isRightRegular_iff_mem_nonZeroDivisorsRight.mpr hReg
  have haReg : IsRegular a :=
    ⟨haRegRight.left_of_commute (fun _ => Commute.all _ _), haRegRight⟩
  exact ⟨U, r, hU, hI,
    isRightRegular_iff_mem_nonZeroDivisorsRight.mp (regular_ringEquiv_symm E haReg).right⟩

end WP.AlgebraicGeometry
