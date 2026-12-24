import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLocalIdealDualLift
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSectionPoleGlobalChange

/-! For the actual retained curve the relative ideal-dual projectivization
with its canonical mark is Cartesian under arbitrary local base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R]
    [Field K] [IsAlgClosed K] {g : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F) (h : 2 < 2 * g)

private abbrev p := F.prestable.projection
private abbrev O (l : Fin D.size) : F.prestable.curve.Opens := (D.opens l).val
private abbrev u (l j : Fin D.size) : Γ(F.prestable.curve, O F D l ⊓ O F D j) :=
  actualOpenFrameTransition (O F D) D.frame l j
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (p F)
  (fun l j => (actualOpenFrameTransition (O F D) D.frame l j).isUnit)
private abbrev q := (a F D).imageι ≫ gradedProjToCoefficients
  (actualAffineSectionRing_grade (p F) (O F D) (u F D))
private abbrev d := actualForgetOnlyMarkCanonical_globalImageMap F
  (O F D) D.frame D.covers (fun l => (D.opens l).property) h

omit [IsLocalRing R] in
private theorem image_over : d F D h ≫ q F D = p F :=
  (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F
    (O F D) D.frame D.covers (fun l => (D.opens l).property) h).2.2.2.1

variable [Algebra ℂ K] [CharZero K] [Algebra R K]
private abbrev t := Spec.algebraMap R K
private abbrev G := cartesianStableFamily F (t (R := R) (K := K))


private abbrev σ := F.prestable.marks 0

omit [IsLocalRing R] in
private theorem retained_over : (σ F ≫ d F D h) ≫ q F D = 𝟙 _ := by
  rw [Category.assoc, image_over]
  exact F.prestable.section_eq 0

omit [IsLocalRing R] in
private theorem retained_closed : IsClosedImmersion (σ F ≫ d F D h) := by
  let _ : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  let _ : IsClosedImmersion ((σ F ≫ d F D h) ≫ q F D) := by
    rw [retained_over]
    infer_instance
  exact IsClosedImmersion.of_comp _ (q F D)

variable {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    {p' : Y ⟶ Spec (CommRingCat.of S)} [IsProper p'] [Flat p']
    [GeometricallyReduced p'] [GeometricallyConnected p']
    {v : Y ⟶ (a F D).image} (H : IsPullback v p' (q F D) (Spec.algebraMap R S))
    (m : Spec (CommRingCat.of S) ⟶ Y) [IsClosedImmersion m]

include H

set_option maxRecDepth 5400 in
set_option maxHeartbeats 6800000 in
-- Apply residue detection on the original contraction before specializing the chart.
/-- The canonical contracted image with nontrivial special contraction has
the actual Cartesian marked relative Proj under arbitrary local base change. -/
theorem actualForgetOnlyMarkCanonical_localIdealDualChange
    (hm : m ≫ p' = 𝟙 _) (hv : m ≫ v = Spec.algebraMap R S ≫ σ F ≫ d F D h)
    (hNodal : HasActualNodalFieldFibres p')
    (hK : ∀ r : R, ¬ IsUnit r → algebraMap R K r = 0)
    (D' : ActualStableCanonicalFiniteFramesArbitraryBase (G F (K := K)))
    (hn : ¬ IsIso (d (G F (K := K)) D' h)) :
    letI : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
    letI : IsLocallyNoetherian (a F D).image := LocallyOfFiniteType.isLocallyNoetherian (q F D)
    letI : IsSeparated (terminal.from (a F D).image) := by
      rw [← terminal.comp_from (q F D)]
      infer_instance
    letI := retained_closed F D h
    Nonempty (ActualMarkedDualGroundChange (σ F ≫ d F D h) m v (Spec.algebraMap R S)) := by
  let _ : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  let _ : IsLocallyNoetherian (a F D).image := LocallyOfFiniteType.isLocallyNoetherian (q F D)
  let _ : IsSeparated (terminal.from (a F D).image) := by
    rw [← terminal.comp_from (q F D)]
    infer_instance
  let _ : IsClosedImmersion (σ F) := stableMarked_section_isClosedImmersion F 0
  let _ := retained_closed F D h
  obtain ⟨B,s,τ,e,hB,hu,_,_,h₂⟩ :=
    actualForgetOnlyMarkCanonical_localPoleGenerators F D h hK D' hn
  have hd := actualCanonicalSimplePole_geometricDualDetection F D h D' hn B s τ h₂
  let y := t (R := R) (K := K)
  let w := pullback.fst (p F) y ≫ d F D h
  let p₀ := pullback.snd (p F) y
  have hw : w ≫ q F D = p₀ ≫ y := by
    rw [Category.assoc, image_over]
    exact pullback.condition
  refine actualNodalSectionPole_globalChange H (σ F ≫ d F D h) m B
    (retained_over F D h) hm hv hNodal hB τ e hu (w.app B.val).hom ?_ hd
  intro r hr
  have he := ConcreteCategory.congr_hom
    (affineGroundConstants_app (q F D) p₀ w hw B.val) r
  change w.app B.val (affineGroundConstants (q F D) B.val r) =
    affineGroundConstants p₀ (w ⁻¹ᵁ B.val) (algebraMap R K r) at he
  rw [hK r hr, map_zero] at he
  exact he

end WP.AlgebraicGeometry.MarkedCurves
