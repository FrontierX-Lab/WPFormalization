import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGeometricCutExact
import Papers.WP.Proof.AlgebraicGeometry.ActualPositivePowerPencilCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalReducedProjectionFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleAffinePencil

/-! Finite flat pencil projection of a nodal curve, on the original
frames and with its literal first coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ pt K) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

open WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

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

variable {e : ℕ} (s t : actualZariskiLinePowerSections O u e)
local notation "nv" => actualZariskiLinePowerSections_nonvanishing O u
local notation "ratio" => actualPositivePowerPencilCoordinate O u

set_option maxHeartbeats 1400000 in
-- Keep track of both opens under the map constructed by gluing.
theorem projection [IsAlgClosed K] [IsReduced X] {g : ℕ}
    (P : PrestableFieldFibre q g) (hu : ∀ i j, IsUnit (u i j))
    (hA : IsAffineOpen (nv s)) (hV : IsAffineOpen (nv t)) (h : nv s ⊔ nv t = ⊤) :
    ∃ E : X ⟶ projectiveLine K, IsFinite E ∧ Flat E ∧
      E ⁻¹ᵁ (linePolynomialChart K false).opensRange = nv s ∧
      (nv s).ι ≫ E =
        sectionMorphism ((nv s).ι ≫ q) ((nv s).topIso.inv (ratio s t)) ≫
          linePolynomialChart K false := by
  let A := nv s
  let V := nv t
  obtain ⟨E, hq, hv, ev, ea⟩ :=
    exists_actualReciprocalProjectiveLineMap_withChart q A V (ratio s t) (ratio t s) h
      (actualPositivePowerPencilCoordinate_basicOpen O u hu s t)
      (actualPositivePowerPencilCoordinate_reciprocal O u hu s t)
  let T := E ⁻¹ᵁ (linePolynomialChart K false).opensRange
  have ha : A ≤ T := by
    intro x hx
    refine ⟨sectionMorphism (A.ι ≫ q) (A.topIso.inv (ratio s t)) ⟨x,hx⟩, ?_⟩
    exact (congrArg (fun m : A.toScheme ⟶ projectiveLine K => m ⟨x,hx⟩) ea).symm
  have hV' : V.ι ⁻¹ᵁ T = V.toScheme.basicOpen (V.topIso.inv (ratio t s)) := by
    dsimp only [T]
    rw [← Scheme.Hom.comp_preimage, ev, Scheme.Hom.comp_preimage,
      chart_overlap, sectionMorphism_preimage_coordinate]
  have he : V ⊓ T = V ⊓ A := by
    rw [← actualPositivePowerPencilCoordinate_basicOpen O u hu t s,
      ← V.ι_image_basicOpen_topIso_inv (ratio t s), ← hV',
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  have he' : E ⁻¹ᵁ (linePolynomialChart K false).opensRange = A := by
    change T = A
    calc T = A ⊔ V ⊓ T := by rw [sup_inf_left, h, top_inf_eq, sup_eq_right.mpr ha]
         _ = A := by rw [he, sup_eq_left.mpr inf_le_right]
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsProper (E ≫ lineStructureMorphism K) := hq.symm ▸ P.proper
  let : IsFinite E := by
    refine IsFinite.iff_isProper_and_isAffineHom.mpr
      ⟨IsProper.of_comp E (lineStructureMorphism K), ?_⟩
    apply isAffineHom_of_forall_exists_isAffineOpen
    intro y
    obtain ⟨b, x, hx⟩ := (lineTwoChartCover K).exists_eq y
    change linePolynomialChart K b x = y at hx
    refine ⟨(linePolynomialChart K b).opensRange, ⟨x, hx⟩,
      isAffineOpen_opensRange (linePolynomialChart K b), ?_⟩
    cases b
    · rwa [he']
    · rwa [hv]
  exact ⟨E, inferInstance, actualNodalCurve_finiteProjectiveLineMap_flat q P E, he', ea⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
