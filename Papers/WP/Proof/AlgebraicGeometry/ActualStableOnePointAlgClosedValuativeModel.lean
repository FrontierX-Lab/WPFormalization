import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedComplement
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualProperMarkedCurveValuativeExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothRationalStalkPrincipal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointFieldIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointNoetherianOriginalShortPoleAlgebra
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointNotCuspOverField
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointRelativePoleFiniteLine

/-! The genuine marked short model over the original algebraically closed field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

variable {K : Type} [Field K]

private theorem affineGroundConstants_appTop {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) :
    affineGroundConstants q V ≫ V.topIso.inv =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (V.ι ≫ q).appTop := by
  have htop : V.ι.appLE V ⊤ (by simp) = V.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have happ : (V.ι ≫ q).appLE ⊤ ⊤ (by simp) = (V.ι ≫ q).appTop :=
    (V.ι ≫ q).appLE_eq_app
  rw [affineGroundConstants, Category.assoc, ← htop, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun f => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f) happ

private theorem zChartIso_from_original_affine {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) (hV : IsAffineOpen V)
    (A B : K)
    (h : letI := (affineGroundConstants q V).hom.toAlgebra
      Nonempty (zChartAlgebra A B ≃ₐ[K] Γ(X, V))) :
    ∃ e : V.toScheme ≅ (chartOpen K A B 2).toScheme,
      e.hom ≫ (chartOpen K A B 2).ι ≫ toBase K A B = V.ι ≫ q := by
  let := (affineGroundConstants q V).hom.toAlgebra
  obtain ⟨e⟩ := h
  let r := (zChartEquiv K A B).trans e.toRingEquiv
  let c := CommRingCat.ofHom (chartGround K A B 2)
  have hc : c ≫ r.toCommRingCatIso.hom = affineGroundConstants q V := by
    ext a
    change e (zChartEquiv K A B (chartGround K A B 2 a)) = algebraMap K Γ(X, V) a
    exact (congrArg e (zChartEquiv_ground K A B a)).trans (e.commutes a)
  let : IsAffine V.toScheme := hV
  let Z := Proj.basicOpenIsoSpec (grading K A B) (variableClass K A B 2)
    (variableClass_degree_one K A B 2) Nat.zero_lt_one
  let b := r.toCommRingCatIso ≪≫ V.topIso.symm
  let E := V.toScheme.isoSpec ≪≫ asIso (Spec.map b.hom) ≪≫ Z.symm
  refine ⟨E, ?_⟩
  simp only [E, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  change V.toScheme.toSpecΓ ≫ Spec.map (r.toCommRingCatIso.hom ≫ V.topIso.inv) ≫
    Z.inv ≫ (chartOpen K A B 2).ι ≫ toBase K A B = V.ι ≫ q
  have hProj : Z.inv ≫ (chartOpen K A B 2).ι ≫ toBase K A B = Spec.map c := by
    rw [Proj.basicOpenIsoSpec_inv_ι_assoc]
    exact intoCurve_toBase K A B 2
  have hSpec : Spec.map (r.toCommRingCatIso.hom ≫ V.topIso.inv) ≫ Spec.map c =
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (V.ι ≫ q).appTop) := by
    rw [← Spec.map_comp, ← Category.assoc, hc, affineGroundConstants_appTop]
  calc
    _ = V.toScheme.toSpecΓ ≫
        Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (V.ι ≫ q).appTop) := by
      rw [hProj, hSpec]
    _ = V.ι ≫ q := by
      rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
        toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

variable [IsAlgClosed K]

private theorem valuationRing_at_smoothFieldMark {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (s : Spec (CommRingCat.of K) ⟶ X) [IsClosedImmersion s]
    (hSmooth : SmoothAt q (s (IsLocalRing.closedPoint K))) :
    ValuationRing (X.presheaf.stalk (s (IsLocalRing.closedPoint K))) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  have hRange : Set.range s = {s (IsLocalRing.closedPoint K)} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact congrArg s (Subsingleton.elim _ _)
    · rintro rfl
      exact Set.mem_range_self _
  have hClosed : IsClosed ({s (IsLocalRing.closedPoint K)} : Set X) :=
    hRange ▸ s.isClosedEmbedding.isClosed_range
  have hPrincipal := actualSmoothAt_closedPoint_maximalIdeal_isPrincipal q _ hClosed hSmooth
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (X.presheaf.stalk (s (IsLocalRing.closedPoint K)))).out 5 2).mp hPrincipal

variable [Algebra ℚ K]

set_option maxHeartbeats 2700000 in
-- The affine scheme isomorphism is extended across the two actual omitted valuation points.
/-- The original affine complement and the actual marked valuation points determine a
noncuspidal projective short presentation over the original algebraically closed field. -/
theorem exists_actualStableOnePointAlgClosed_puncturedMarkedShortModel
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) 1 1) :
    ∃ (A B : K) (E : F.prestable.curve ≅ projectiveCurve K A B),
      E.hom ≫ toBase K A B = F.prestable.projection ∧
        F.prestable.marks 0 ≫ E.hom = mark K A B ∧ (A ≠ 0 ∨ B ≠ 0) := by
  let : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  let : CharZero (IsLocalRing.ResidueField K) :=
    charZero_of_injective_ringHom ((algebraMap K (IsLocalRing.ResidueField K)).comp
      (algebraMap ℚ K)).injective
  let X := F.prestable.curve
  let q := F.prestable.projection
  let σ := F.prestable.marks (0 : Fin 1)
  let k := IsLocalRing.closedPoint K
  obtain ⟨U, V, t, ε, hV, hCover, hBasic, hReg, _, hPre, hEval, hKer⟩ :=
    exists_actualStableRelativeOriginalMarkedPoleChart F (0 : Fin 1)
  obtain ⟨_, V₁, _, hV₁, _, _, _, hAffineV₁, _⟩ :=
    exists_actualStableOnePoint_noetherianFiniteLineWithAffineMarkedComplement F
  have hAffineV : IsAffineOpen V := (SetLike.coe_injective (hV₁.trans hV.symm)) ▸ hAffineV₁
  have hEval' : ε = actualMarkedOpenEvaluation σ U.val hPre.ge := hEval
  have hKer' : RingHom.ker (actualMarkedOpenEvaluation σ U.val hPre.ge) = Ideal.span {t} :=
    hEval' ▸ hKer
  obtain ⟨A, B, _, _, _, _, _, _, _, e₀, _⟩ :=
    exists_actualStableOnePointNoetherianOriginalShortPoleAlgebra F U.val V U.property
      hCover hV hPre.ge t hReg hBasic hKer'
  let Y := projectiveCurve K A B
  let p := toBase K A B
  let τ := mark K A B
  let Z := chartOpen K A B 2
  let : IsIntegral X := actualStableOnePointField_isIntegral F
  let : IsIntegral Y := projectiveCurve_isIntegral K A B
  let : IsProper q := F.prestable.proper
  let : IsProper p := toBase_isProper K A B
  let : IsClosedImmersion σ := stableMarked_section_isClosedImmersion F 0
  let : IsClosedImmersion τ := mark_isClosedImmersion K A B
  have hSmooth : SmoothAt p (τ k) := by
    refine ⟨Spec (CommRingCat.of (SmoothMarkRing K A B)), smoothMarkIntoCurve K A B,
      smoothMarkIntoCurve_isOpenImmersion K A B, smoothMarkLift K A B k, ?_,
      smoothMarkIntoCurve_relativeDimensionOne K A B⟩
    exact congrArg (fun f : Spec (CommRingCat.of K) ⟶ Y => f k) (smoothMarkLift_factor K A B)
  let : ValuationRing (X.presheaf.stalk (σ k)) :=
    valuationRing_at_smoothFieldMark q σ (actualStableMark_smoothAt_overField F 0 k)
  let : ValuationRing (Y.presheaf.stalk (τ k)) := valuationRing_at_smoothFieldMark p τ hSmooth
  have hZ : (Z : Set Y) = (Set.range τ)ᶜ := by
    rw [range_mark_eq_complement_affineChart K A B, compl_compl]
  have omittedX (x : X) (hx : x ≠ σ k) : x ∈ V := by
    change x ∈ (V : Set X)
    rw [hV]
    rintro ⟨z, rfl⟩
    exact hx (congrArg σ (Subsingleton.elim z k))
  have omittedY (y : Y) (hy : y ≠ τ k) : y ∈ Z := by
    change y ∈ (Z : Set Y)
    rw [hZ]
    rintro ⟨z, rfl⟩
    exact hy (congrArg τ (Subsingleton.elim z k))
  obtain ⟨e, he⟩ := zChartIso_from_original_affine q V hAffineV A B ⟨e₀⟩
  have hNonemptyZ : (Z : Set Y).Nonempty := by
    let : IsDomain (zChartAlgebra A B) := zChartAlgebra_isDomain K A B
    let d := zChartEquiv K A B
    let : IsDomain (chartRing K A B 2) := Function.Injective.isDomain d.toRingHom d.injective
    let E₀ := Proj.basicOpenIsoSpec (grading K A B) (variableClass K A B 2)
      (variableClass_degree_one K A B 2) Nat.zero_lt_one
    let z : Spec (CommRingCat.of (chartRing K A B 2)) := Classical.choice inferInstance
    exact ⟨(E₀.inv z).val, (E₀.inv z).property⟩
  obtain ⟨z, hz⟩ := id hNonemptyZ
  let x := e.inv (⟨z, hz⟩ : Z.toScheme)
  obtain ⟨E, hBase, hRestrict⟩ :=
    exists_actualProperIso_of_openIso_and_omittedValuationPoints q p V Z
      (V.2.dense ⟨x.val, x.property⟩) (Z.2.dense hNonemptyZ) (σ k) (τ k)
      omittedX omittedY e he
  have hMarkPoint : E.hom (σ k) = τ k := by
    by_contra h
    let z' : Z.toScheme := ⟨E.hom (σ k), omittedY _ h⟩
    let x' := e.inv z'
    have hx' : E.hom x'.val = E.hom (σ k) := by
      have hApply := congrArg (fun g : V.toScheme ⟶ Y => g x') hRestrict
      have hInv : e.hom x' = z' := congrArg (fun g : Z.toScheme ⟶ Z.toScheme => g z') e.inv_hom_id
      exact hApply.trans (congrArg Subtype.val hInv)
    have hx : x'.val = σ k := E.hom.homeomorph.injective hx'
    have hxV : σ k ∈ (V : Set X) := hx ▸ x'.property
    rw [hV] at hxV
    exact hxV (Set.mem_range_self k)
  have hMark : σ ≫ E.hom = τ := by
    apply ext_of_apply_closedPoint_eq p
    · rw [Category.assoc, hBase]
      exact F.prestable.section_eq 0
    · exact mark_section K A B
    · exact hMarkPoint
  have hModel : ∃ E : X ≅ Y, E.hom ≫ p = q ∧ σ ≫ E.hom = τ := ⟨E, hBase, hMark⟩
  have hPuncture : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    obtain ⟨hA, hB⟩ := h
    have hModel' : ∃ E : X ≅ projectiveCurve K A B,
        E.hom ≫ toBase K A B = q ∧ σ ≫ E.hom = mark K A B := hModel
    rw [hA, hB] at hModel'
    obtain ⟨E₀, hBase₀, hMark₀⟩ := hModel'
    exact actualStableOnePoint_not_markedIso_cuspidal_overField F E₀ hBase₀ hMark₀
  exact ⟨A, B, E, hBase, hMark, hPuncture⟩

end WP.AlgebraicGeometry.MarkedCurves
