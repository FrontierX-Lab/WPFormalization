import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSimultaneousSimplePoles
import Papers.WP.Proof.AlgebraicGeometry.ActualBoundedPoleDifference

/-! Both affine opens of the pencil with prescribed pole order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.BoundedPole

open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open scoped WP.Geometry.RelativeP1

variable {K : Type} [Field K] {X : Scheme.{0}}

private theorem sectionMorphism_preimage_coordinate (q : X ⟶ Spec (CommRingCat.of K))
    (s : Γ(X, ⊤)) :
    sectionMorphism q s ⁻¹ᵁ PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) =
      X.basicOpen s := by
  erw [← @basicOpen_eq_of_affine (CommRingCat.of (Polynomial K)) Polynomial.X,
    Scheme.preimage_basicOpen_top]
  have h := congrArg (fun g : CommRingCat.of (Polynomial K) ⟶ Γ(X, ⊤) => g Polynomial.X)
    (sectionMorphism_coordinates q s)
  change (sectionMorphism q s).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv Polynomial.X) =
      Polynomial.eval₂ (constants q).hom s Polynomial.X at h
  rw [Polynomial.eval₂_X] at h
  rw [h]

private theorem chart_overlap :
    linePolynomialChart K true ⁻¹ᵁ (linePolynomialChart K false).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) := by
  let ρ := Polynomial.evalRingHom (0 : K)
  have hCoeff : coefficientMap K K ρ = RingHom.id K :=
    RingHom.ext fun _ => Polynomial.eval_C
  have hChart (b : Bool) : polynomialChart K K ρ b ≫ toLine K K ρ = linePolynomialChart K b := by
    rw [polynomialChart_original, hCoeff, Polynomial.mapRingHom_id]
    change Spec.map (𝟙 (CommRingCat.of (Polynomial K))) ≫ linePolynomialChart K b = _
    rw [Spec.map_id, Category.id_comp]
  rw [← hChart true, Scheme.Hom.comp_preimage, ← polynomialChart_range K K ρ false]
  exact chart_preimage_other K K ρ true

private theorem second_preimage (q : X ⟶ Spec (CommRingCat.of K))
    (A V : X.Opens) (g : Γ(X, A)) (f : Γ(X, V)) (hc : A ⊔ V = ⊤)
    (E : X ⟶ projectiveLine K)
    (hV : V.ι ≫ E = sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ≫ linePolynomialChart K true)
    (hA : A.ι ≫ E = sectionMorphism (A.ι ≫ q) (A.topIso.inv g) ≫ linePolynomialChart K false) :
    E ⁻¹ᵁ (linePolynomialChart K false).opensRange = A ⊔ X.basicOpen f := by
  let T := E ⁻¹ᵁ (linePolynomialChart K false).opensRange
  have ha : A ≤ T := by
    intro x hx
    refine ⟨sectionMorphism (A.ι ≫ q) (A.topIso.inv g) ⟨x,hx⟩, ?_⟩
    exact (congrArg (fun m : A.toScheme ⟶ projectiveLine K => m ⟨x,hx⟩) hA).symm
  have hv : V.ι ⁻¹ᵁ T = V.toScheme.basicOpen (V.topIso.inv f) := by
    dsimp only [T]
    rw [← Scheme.Hom.comp_preimage, hV, Scheme.Hom.comp_preimage,
      chart_overlap, sectionMorphism_preimage_coordinate]
  have he : V ⊓ T = X.basicOpen f := by
    rw [← V.ι_image_basicOpen_topIso_inv f, ← hv,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  change T = _
  rw [← he, sup_inf_left, hc, top_inf_eq, sup_eq_right.mpr ha]

set_option maxHeartbeats 1300000 in
-- Locate the exact preimages of both polynomial charts under a finite projection.
/-- Prescribe a common order of poles on all components and obtain two affine opens. -/
theorem SimpleChart.affine_pencil [IsAlgClosed K] [IsReduced X] {genus : ℕ}
    {q : X ⟶ Spec (CommRingCat.of K)} (C : SimpleChart q) (F : PrestableFieldFibre q genus)
    (d : ℕ) (hd : 2 * genus + 2 ≤ d) :
    ∃ (b : Γ(X, C.U)) (f : Γ(X, C.V)),
      PencilLift.Matches C.t d (1 + C.t * b) f ∧
      IsAffineOpen C.V ∧ IsAffineOpen (X.basicOpen (1 + C.t * b) ⊔ X.basicOpen f) ∧
      X.basicOpen (1 + C.t * b) ⊔ C.V = ⊤ := by
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let : Module.Finite K (nativeStructureCohomology q 1) := F.finiteH1
  have hdim : Module.finrank K (nativeStructureCohomology q 1) = genus := F.genus
  obtain ⟨b, f, hp⟩ := prescribed q C.U C.V C.cover C.t C.basic d (hdim.symm ▸ hd) 1
  obtain ⟨g,hAv,⟨w,hg⟩,hr⟩ :=
    exists_actualReciprocalPositivePoleCharts C.U C.V C.cover C.t C.basic d b f hp
  let A := X.basicOpen (1 + C.t * b)
  have hAU : A ≤ C.U := X.basicOpen_le _
  have hb : X.basicOpen g = A ⊓ C.V := by
    rw [hg, X.basicOpen_mul, X.basicOpen_pow _ (show 0 < d by omega),
      X.basicOpen_of_isUnit w.isUnit, Scheme.basicOpen_res, C.basic, ← inf_assoc,
      inf_eq_left.mpr hAU, inf_eq_left.mpr inf_le_left]
  obtain ⟨E, hE, hEV, hV, hA⟩ :=
    exists_actualReciprocalProjectiveLineMap_withChart q A C.V g f hAv hb hr
  let : IsFinite E := actualNodalCurve_finite_of_chart_meets_components q F E hE _ hEV C.meets
  refine ⟨b, f, hp.symm, ?_, ?_, hAv⟩
  · rw [← hEV]
    exact (isAffineOpen_opensRange (linePolynomialChart K true)).preimage E
  · rw [← second_preimage q A C.V g f hAv E hV hA]
    exact (isAffineOpen_opensRange (linePolynomialChart K false)).preimage E

end WP.AlgebraicGeometry.MarkedCurves.BoundedPole
