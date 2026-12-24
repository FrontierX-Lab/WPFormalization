import Papers.WP.Proof.Geometry.ActualFourMarkedStableDivisorOnOriginalConic
import Papers.WP.Proof.Geometry.ActualFourMarkedOriginalMarkedDivisorModule
import Papers.WP.Proof.Geometry.ActualFourMarkedCanonicalNativeAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealLocalEquations

/-! The genuine stable logarithmic twist restricts to the Hom of the
original four-mark ideal and the actual canonical module on the conic. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.GlobalFourMarked WP.Geometry.GlobalStability WP.Geometry.ThreePatchBase
open WP.Geometry.OriginalMarkedCartier WP.Geometry.SectionConormal
open WP.Geometry.SectionConormal.Comparison WP.Geometry.ModuleHomSheaf

namespace WP.Geometry.GlobalConormal

open ProjectiveMarkedSmoothing

variable (K : Type) [Field K]

private abbrev F (i : Fin 3) := changedFourMarkedStableFamily K (localBase K i)
private abbrev D (i : Fin 3) := actualStableMarkingDivisorIdeal (F K i)
private abbrev e (i : Fin 3) := actualFourMarkedCanonicalLocalIso K i
private abbrev P (i : Fin 3) := (D K i).comap (e K i).hom

private theorem pulledPrincipalSpan {R S : Type} [CommRing R] [CommRing S]
    (E : R ≃+* S) (a : S) :
    (Ideal.span {a}).comap E.toRingHom = Ideal.span {E.symm a} := by
  have h : (Ideal.span {E.symm a}).map E.toRingHom = Ideal.span {a} := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {E (E.symm a)} = _
    rw [E.apply_symm_apply]
  rw [← h]
  exact Ideal.comap_map_of_bijective (f := E.toRingHom) (I := Ideal.span {E.symm a}) E.bijective

private theorem pulledRightRegular {R S : Type} [CommRing R] [CommRing S]
    (E : R ≃+* S) (a : S) (ha : a ∈ nonZeroDivisorsRight S) :
    E.symm a ∈ nonZeroDivisorsRight R := by
  intro b hb
  apply E.injective
  rw [map_zero]
  apply ha (E b)
  rw [← E.apply_symm_apply a, ← map_mul, hb, map_zero]

private theorem originalPulledDivisor_regular (i : Fin 3) (x : Family K) :
    ∃ (V : (Family K).affineOpens) (r : Γ(Family K, V.val)), x ∈ V.val ∧
      (P K i).ideal V = Ideal.span {r} ∧ r ∈ nonZeroDivisorsRight Γ(Family K, V.val) := by
  let f := (e K i).hom
  obtain ⟨U, r, hx, hU, hr⟩ := actualStableMarkingDivisorIdeal_effectiveCartier_over_any_base
    (F K i) (f x)
  let V : (Family K).affineOpens := ⟨f ⁻¹ᵁ U.val, U.property.preimage_of_isIso f⟩
  let W : (F K i).prestable.curve.affineOpens :=
    ⟨f ''ᵁ V.val, V.property.image_of_isOpenImmersion f⟩
  have hW : W = U := Subtype.ext (by
    change f ''ᵁ (f ⁻¹ᵁ U.val) = U.val
    rw [f.image_preimage_eq_opensRange_inf, Scheme.Hom.opensRange_of_isIso, top_inf_eq])
  have hGenerator : ∃ a : Γ((F K i).prestable.curve, W.val),
      (D K i).ideal W = Ideal.span {a} ∧
      a ∈ nonZeroDivisorsRight Γ((F K i).prestable.curve, W.val) := by
    rw [hW]
    exact ⟨r, hU, hr⟩
  obtain ⟨a, ha, haReg⟩ := hGenerator
  let E : Γ(Family K, V.val) ≃+* Γ((F K i).prestable.curve, W.val) :=
    (f.appIso V.val).symm.commRingCatIsoToRingEquiv
  refine ⟨V, E.symm a, hx, ?_, pulledRightRegular E a haReg⟩
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  change ((D K i).ideal W).comap E.toRingHom = _
  rw [ha]
  exact pulledPrincipalSpan E a

private abbrev divisorMap (i : Fin 3) : (P K i).subscheme ⟶ (D K i).subscheme :=
  ((D K i).comapIso (e K i).hom).hom ≫ pullback.snd _ _

private theorem divisorSquare (i : Fin 3) :
    (P K i).subschemeι ≫ (e K i).hom = divisorMap K i ≫ (D K i).subschemeι := by
  rw [divisorMap, Category.assoc, ← pullback.condition,
    Scheme.IdealSheafData.comapIso_hom_fst_assoc]

/-- The originally constructed stable marking ideal pulls back to the
same categorical four-mark kernel on each original conic. -/
def actualFourMarkedStableMarkingIdealOnConic (i : Fin 3) :
    (Scheme.Modules.pullback (e K i).hom).obj (actualStableMarkingIdealModule (F K i)) ≅
      markedIdealSheaf K := by
  let σ := (D K i).subschemeι
  let τ := (P K i).subschemeι
  let b := beta σ τ (e K i).hom (divisorMap K i) (divisorSquare K i)
  let : IsIso b := by
    apply cartierBeta_isIso_of_regular_local_equations σ τ (e K i).hom (divisorMap K i)
      (divisorSquare K i)
    · simp only [σ, τ, Scheme.IdealSheafData.ker_subschemeι]
    · intro x
      simpa only [σ, Scheme.IdealSheafData.ker_subschemeι] using
        actualStableMarkingDivisorIdeal_effectiveCartier_over_any_base (F K i) x
    · intro x
      simpa only [τ, Scheme.IdealSheafData.ker_subschemeι] using
        originalPulledDivisor_regular K i x
  refine asIso b ≪≫ originalMarkedDivisorModuleIso K τ ?_
  change (P K i).subschemeι.ker = markedIdealData K
  rw [Scheme.IdealSheafData.ker_subschemeι]
  exact actualFourMarkedStableDivisorOnOriginalConic K i

/-- The isomorphism retains the actual inclusions of both original
marking modules into the same structure sheaf of the original conic. -/
@[reassoc] theorem actualFourMarkedStableMarkingIdealOnConic_inclusion (i : Fin 3) :
    (actualFourMarkedStableMarkingIdealOnConic K i).hom ≫ markedIdealInclusion K =
      (Scheme.Modules.pullback (e K i).hom).map (inclusion (D K i).subschemeι) ≫
        (unitPullbackIso (e K i).hom).hom := by
  simp only [actualFourMarkedStableMarkingIdealOnConic, Iso.trans_hom, Category.assoc,
    originalMarkedDivisorModuleIso_inclusion, asIso_hom, beta_inclusion]

local instance pulledDivisorSeparated : (Family K).IsSeparated := by
  let p := structureMorphism K ≫ (markedBaseIso K).hom
  let : IsProper (structureMorphism K) := structureMorphism_proper K
  let : IsProper p := inferInstanceAs (IsProper (structureMorphism K ≫ (markedBaseIso K).hom))
  constructor
  rw [← terminal.comp_from p]
  infer_instance

/-- The logarithmic twist uses the original marking ideal and the atlas of
the actual canonical dual modules on the original three affine charts. -/
def actualFourMarkedStableCanonicalLogarithmicTwistOnConic (i : Fin 3) :
    actualFourMarkedOriginalStableCanonicalLogLine K i ≅
      homSheaf (Family K) (markedIdealSheaf K)
        (actualCanonicalModuleAtlasLine (actualFourMarkedCanonicalNativeFrames K)) := by
  let f := (e K i).hom
  let M := actualStableCanonicalModuleLine_arbitraryBase (F K i)
  let := actualStableMarkedLogarithmicTwist_homComparison_isIso_over_any_base (F K i) f M
  exact asIso (Pullback.comparison f (actualStableMarkingIdealModule (F K i)) M) ≪≫
    Pullback.homIso (Family K) (actualFourMarkedStableMarkingIdealOnConic K i)
      (actualFourMarkedStableCanonicalNativeAtlasIso K i)

end WP.Geometry.GlobalConormal
