import Papers.WP.Proof.AlgebraicGeometry.ActualCombinedReciprocalPoles
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurveFiniteProjectiveLineMap
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentAmbientPolePoint
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualProperFiniteOnComponents
import Papers.WP.Proof.AlgebraicGeometry.ActualReciprocalProjectiveLineMap
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange

/-! The entire original proper nodal curve, with all its irreducible components,
admits a finite morphism to the original projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- The punctured original curve and a genuine affine neighbourhood
of its prescribed rational Cartier point carry reciprocal functions
with exactly that pole support on the original curve. -/
theorem exists_actualPrincipalPoleOnAffineNeighbourhood
    (q : X ⟶ Spec (CommRingCat.of K)) [NoetherianSpace X]
    [Module.Finite K (nativeStructureCohomology q 1)] (U : X.Opens) (hU : IsAffineOpen U)
    (j : Spec (CommRingCat.of K) ⟶ U.toScheme) (hGround : j ≫ U.ι ≫ q = 𝟙 _)
    (t : Γ(X, U)) (hKer : RingHom.ker (U.topIso.inv ≫ j.appTop).hom = Ideal.span {t})
    (V : X.Opens) (hV : (V : Set X) = (Set.range (j ≫ U.ι))ᶜ) :
    ∃ (A : X.Opens) (g : Γ(X, A)) (f : Γ(X, V)),
      IsAffineOpen A ∧ A ≤ U ∧ (∃ a : Γ(X, U), A = X.basicOpen a) ∧
        A ⊔ V = ⊤ ∧ X.basicOpen g = A ⊓ V ∧
        actualPoleRestrict (show A ⊓ V ≤ A from inf_le_left) g *
          actualPoleRestrict (show A ⊓ V ≤ V from inf_le_right) f = 1 := by
  classical
  let : IsClosedImmersion (j ≫ U.ι) :=
    isClosedImmersion_of_comp_eq_id q (j ≫ U.ι) (by simpa [Category.assoc] using hGround)
  have hCover : U ⊔ V = ⊤ := by
    apply top_unique
    intro x _
    by_cases h : x ∈ Set.range (j ≫ U.ι)
    · obtain ⟨p, rfl⟩ := h
      exact Or.inl (j p).property
    · exact Or.inr (hV.symm ▸ h)
  have ht : X.basicOpen t = U ⊓ V := by
    apply Opens.ext
    exact (congrArg SetLike.coe
      (actualRationalPoint_basicOpen_eq_complement hU j (j ≫ U.ι) rfl t hKer)).trans
      (congrArg (fun W : Set X => (U : Set X) ∩ W) hV.symm)
  obtain ⟨d, hd, a, f, hPole⟩ := exists_actualPositivePoleEquation q U V hCover t ht
  obtain ⟨g, hAv, ⟨w, hg⟩, hfg⟩ :=
    exists_actualReciprocalPositivePoleCharts U V hCover t ht d a f hPole
  let A := X.basicOpen (1 + t * a)
  have hAU : A ≤ U := X.basicOpen_le _
  refine ⟨A, g, f, hU.basicOpen _, hAU, ⟨_, rfl⟩, hAv, ?_, hfg⟩
  rw [hg, X.basicOpen_mul, X.basicOpen_pow _ hd, X.basicOpen_of_isUnit w.isUnit,
    Scheme.basicOpen_res, ht, ← inf_assoc, inf_eq_left.mpr hAU, inf_eq_left.mpr inf_le_left]

private theorem exists_actualPrincipalPole
    (q : X ⟶ Spec (CommRingCat.of K)) [NoetherianSpace X]
    [Module.Finite K (nativeStructureCohomology q 1)] (U : X.Opens) (hU : IsAffineOpen U)
    (j : Spec (CommRingCat.of K) ⟶ U.toScheme) (hGround : j ≫ U.ι ≫ q = 𝟙 _)
    (t : Γ(X, U)) (hKer : RingHom.ker (U.topIso.inv ≫ j.appTop).hom = Ideal.span {t})
    (V : X.Opens) (hV : (V : Set X) = (Set.range (j ≫ U.ι))ᶜ) :
    ∃ (A : X.Opens) (g : Γ(X, A)) (f : Γ(X, V)),
      A ⊔ V = ⊤ ∧ X.basicOpen g = A ⊓ V ∧
        actualPoleRestrict (show A ⊓ V ≤ A from inf_le_left) g *
          actualPoleRestrict (show A ⊓ V ≤ V from inf_le_right) f = 1 := by
  obtain ⟨A, g, f, _, _, _, hCov, hBasic, hInv⟩ :=
    exists_actualPrincipalPoleOnAffineNeighbourhood q U hU j hGround t hKer V hV
  exact ⟨A, g, f, hCov, hBasic, hInv⟩

set_option maxHeartbeats 1400000 in
-- The proper restrictions factor through the actual closed component schemes.
/-- An actual projective-line morphism on the original proper nodal curve is
finite when its specified finite chart and its poles meet every component. -/
theorem actualNodalCurve_finite_of_chart_meets_components [IsAlgClosed K] [IsReduced X]
    {genus : ℕ} (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q genus)
    (E : X ⟶ projectiveLine K) (hE : E ≫ lineStructureMorphism K = q) (V : X.Opens)
    (hEV : E ⁻¹ᵁ (linePolynomialChart K true).opensRange = V)
    (hMeets : ∀ Z ∈ irreducibleComponents X, ∃ x ∈ Z, ∃ y ∈ Z, x ∈ V ∧ y ∉ V) :
    IsFinite E := by
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsProper (E ≫ lineStructureMorphism K) := hE.symm ▸ ‹IsProper q›
  let : IsProper E := IsProper.of_comp E (lineStructureMorphism K)
  let : IsIntegral (projectiveLine K) :=
    WP.Geometry.ProjectiveLineGeometry.projectiveLine_integral K
  apply WPPapers.actualProper_isFinite_of_finiteOn_components E
  intro Z hZ
  let Z₀ : Closeds X := ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
  let I := vanishingIdeal Z₀
  let i := I.subschemeι
  have hi : Set.range i = Z := I.range_subschemeι
  have hCi : Set.range i ∈ irreducibleComponents X := hi.symm ▸ hZ
  let : IsReduced I.subscheme := vanishingIdeal_subscheme_isReduced Z₀
  let : IsIntegral I.subscheme := actualReducedClosedComponent_isIntegral i hCi
  let : NoetherianSpace ↥I.subscheme := i.isClosedEmbedding.isInducing.noetherianSpace
  have hDim := actualNodal_closedComponent_dimension_eq_one q F.nodal i hCi
  obtain ⟨x, hx, y, hy, hxV, hyV⟩ := hMeets Z hZ
  obtain ⟨x₀, rfl⟩ := (hi.symm ▸ hx : x ∈ Set.range i)
  obtain ⟨y₀, rfl⟩ := (hi.symm ▸ hy : y ∈ Set.range i)
  have hDistinct : (i ≫ E) x₀ ≠ (i ≫ E) y₀ := by
    intro he
    apply hyV
    rw [← hEV] at hxV ⊢
    change (i ≫ E) y₀ ∈ (linePolynomialChart K true).opensRange
    exact he ▸ (show (i ≫ E) x₀ ∈ (linePolynomialChart K true).opensRange from hxV)
  have hP := (line_dimension K).le
  let : IsProper (i ≫ E) := inferInstanceAs (IsProper (i ≫ E))
  let : IsDominant (i ≫ E) := actualIntegralCurve_properNonconstant_isDominant
    (i ≫ E) hP hDistinct
  exact actualIntegralCurve_properDominant_isFinite (i ≫ E) hDim.le hP ⟨_, _, hDistinct⟩

set_option maxHeartbeats 2800000 in
-- The actual component points, covers, and scheme morphisms elaborate together.
/-- The original finite projective-line projection can be chosen with all
poles in a given open containing every component generic point. -/
theorem exists_actualNodalCurve_finiteProjectiveLineMap_polesInGenericOpen
    [IsAlgClosed K] [IsReduced X] {genus : ℕ} (q : X ⟶ Spec (CommRingCat.of K))
    (F : PrestableFieldFibre q genus) (G : X.Opens)
    (hGeneric : ∀ Z (hZ : Z ∈ irreducibleComponents X), hZ.1.genericPoint ∈ G) :
    ∃ E : X ⟶ projectiveLine K, E ≫ lineStructureMorphism K = q ∧ IsFinite E ∧
      let V := E ⁻¹ᵁ (linePolynomialChart K true).opensRange
      V ⊔ G = ⊤ ∧
        ∀ Z ∈ irreducibleComponents X, ∃ x ∈ Z, ∃ y ∈ Z, x ∈ V ∧ y ∉ V := by
  classical
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let : Module.Finite K (nativeStructureCohomology q 1) := F.finiteH1
  let L := {Z : Set X // Z ∈ irreducibleComponents X}
  let : Finite L := (NoetherianSpace.finite_irreducibleComponents (α := ↥X)).to_subtype
  choose U hU j t hSmooth hUZ hDisj hGround hKer using fun Z : L =>
    actualNodal_componentAmbientPrincipalRationalPoint_in q F.nodal Z.property G
      (hGeneric Z.val Z.property)
  let s (Z : L) := j Z ≫ (U Z).ι
  have hs (Z : L) : s Z ≫ q = 𝟙 _ := by simpa [s, Category.assoc] using hGround Z
  let V (Z : L) : X.Opens :=
    letI : IsClosedImmersion (s Z) := isClosedImmersion_of_comp_eq_id q (s Z) (hs Z)
    ⟨(Set.range (s Z))ᶜ, (s Z).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  choose A g f hCover hBasic hRec using fun Z : L =>
    exists_actualPrincipalPole q (U Z) (hU Z) (j Z) (hGround Z) (t Z) (hKer Z) (V Z) rfl
  have hPoleIn (Z : L) (z : Spec (CommRingCat.of K)) : s Z z ∈ Z.val :=
    hUZ Z (j Z z).property
  have hPoleOff (Z W : L) (hne : Z ≠ W) (z : Spec (CommRingCat.of K)) :
      s Z z ∉ W.val :=
    fun hw => Set.disjoint_left.mp
      (hDisj Z W.val W.property (fun h => hne (Subtype.ext h.symm))) (j Z z).property hw
  have hDisjoint (Z W : L) (hne : Z ≠ W) (x : X) (hx : x ∉ V Z) : x ∈ V W := by
    change x ∈ (Set.range (s W))ᶜ
    have hZ : x ∈ Set.range (s Z) := not_not.mp hx
    obtain ⟨z, rfl⟩ := hZ
    rintro ⟨w, hw⟩
    exact hPoleOff Z W hne z (hw ▸ hPoleIn W w)
  obtain ⟨B, b, v, hB, hv, hCompat⟩ :=
    exists_actualCombinedReciprocalPoles A V g f hCover hBasic hDisjoint hRec
  obtain ⟨E, hE, hEV, -, -⟩ :=
    exists_actualReciprocalProjectiveLineMap_withChart q B (iInf V) b v hB hv hCompat
  have hPoleSmooth : iInf V ⊔ G = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ iInf V
    · exact Or.inl hx
    · right
      change x ∉ (↑(iInf V) : Set X) at hx
      rw [Opens.coe_iInf V] at hx
      obtain ⟨J, j₀, hj₀⟩ : ∃ J, ∃ j₀, s J j₀ = x := by
        by_contra! h
        exact hx (Set.mem_iInter.mpr fun J ⟨j₀, hj₀⟩ => h J j₀ hj₀)
      exact hj₀ ▸ hSmooth J (j J j₀).property
  have hMeets : ∀ Z ∈ irreducibleComponents X,
      ∃ x ∈ Z, ∃ y ∈ Z, x ∈ iInf V ∧ y ∉ iInf V := by
    intro Z hZ
    let Z₀ : Closeds X := ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
    let I := vanishingIdeal Z₀
    let i := I.subschemeι
    let C : L := ⟨Z, hZ⟩
    have hi : Set.range i = Z := I.range_subschemeι
    have hCi : Set.range i ∈ irreducibleComponents X := hi.symm ▸ hZ
    let : IsReduced I.subscheme := vanishingIdeal_subscheme_isReduced Z₀
    let : IsIntegral I.subscheme := actualReducedClosedComponent_isIntegral i hCi
    let : NoetherianSpace ↥I.subscheme :=
      i.isClosedEmbedding.isInducing.noetherianSpace
    have hDim := actualNodal_closedComponent_dimension_eq_one q F.nodal i hCi
    let k := IsLocalRing.closedPoint K
    obtain ⟨y, hy⟩ := (hi.symm ▸ hPoleIn C k : s C k ∈ Set.range i)
    have hOther : ∃ x : I.subscheme, x ≠ y := by
      by_contra! h
      let : Subsingleton ↥I.subscheme := ⟨fun a b => (h a).trans (h b).symm⟩
      have hzero := topologicalKrullDim_zero_of_discreteTopology ↥I.subscheme
      rw [hDim] at hzero
      norm_num at hzero
    obtain ⟨x, hx⟩ := hOther
    have hxFinite : i x ∈ iInf V := by
      change i x ∈ (↑(iInf V) : Set X)
      rw [Opens.coe_iInf V]
      apply Set.mem_iInter.mpr
      intro J
      change i x ∉ Set.range (s J)
      rintro ⟨z, hz⟩
      by_cases hJC : J = C
      · subst J
        have hzk : z = k := Subsingleton.elim _ _
        exact hx (i.isClosedEmbedding.injective
          (hz.symm.trans ((congrArg (s C) hzk).trans hy.symm)))
      · have hxC : i x ∈ Z := hi ▸ Set.mem_range_self x
        exact hPoleOff J C hJC z (show s J z ∈ Z from hz.symm ▸ hxC)
    have hyInfinite : i y ∉ iInf V := by
      intro hn
      have hm := iInf_le V C hn
      exact hm ⟨k, hy.symm⟩
    exact ⟨i x, hi ▸ Set.mem_range_self x, i y, hi ▸ Set.mem_range_self y,
      hxFinite, hyInfinite⟩
  refine ⟨E, hE, actualNodalCurve_finite_of_chart_meets_components q F E hE _ hEV hMeets, ?_⟩
  dsimp only
  rw [hEV]
  exact ⟨hPoleSmooth, hMeets⟩

/-- The original finite projective-line projection can be chosen with all
poles in the original smooth locus and at least one on each component. -/
theorem exists_actualNodalCurve_finiteProjectiveLineMap_smoothPoles [IsAlgClosed K] [IsReduced X]
    {genus : ℕ} (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation q]
    (F : PrestableFieldFibre q genus) :
    ∃ E : X ⟶ projectiveLine K, E ≫ lineStructureMorphism K = q ∧ IsFinite E ∧
      let V := E ⁻¹ᵁ (linePolynomialChart K true).opensRange
      V ⊔ q.smoothLocus = ⊤ ∧
        ∀ Z ∈ irreducibleComponents X, ∃ x ∈ Z, ∃ y ∈ Z, x ∈ V ∧ y ∉ V := by
  apply exists_actualNodalCurve_finiteProjectiveLineMap_polesInGenericOpen q F q.smoothLocus
  intro Z hZ
  exact actualNodal_componentGenericPoint_mem_smoothLocus q F.nodal hZ
    (hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ))

/-- A reduced prestable field fibre over an algebraically closed field has an
actual finite map over that field to the original projective line. -/
theorem exists_actualNodalCurve_finiteProjectiveLineMap [IsAlgClosed K] [IsReduced X]
    {genus : ℕ} (q : X ⟶ Spec (CommRingCat.of K))
    (F : PrestableFieldFibre q genus) :
    ∃ f : X ⟶ projectiveLine K, f ≫ lineStructureMorphism K = q ∧ IsFinite f := by
  let : IsProper q := F.proper
  let : LocallyOfFinitePresentation q :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨E, hE, hFinite, -⟩ :=
    exists_actualNodalCurve_finiteProjectiveLineMap_smoothPoles q F
  exact ⟨E, hE, hFinite⟩

end WP.AlgebraicGeometry.MarkedCurves
