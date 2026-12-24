import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeGeometricFiniteness
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLiftCoefficientOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLocalIdealDualLift

/-! Finiteness of the actual marked lift to the retained ideal dual Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves


variable {R K : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R]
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

private theorem image_over : d F D h ≫ q F D = p F :=
  (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F
    (O F D) D.frame D.covers (fun l => (D.opens l).property) h).2.2.2.1

variable [Algebra R K]
private abbrev t := Spec.algebraMap R K
private abbrev G := cartesianStableFamily F (t (R := R) (K := K))


private abbrev σ := F.prestable.marks 0

private theorem retained_over : (σ F ≫ d F D h) ≫ q F D = 𝟙 _ := by
  rw [Category.assoc, image_over]
  exact F.prestable.section_eq 0

private theorem retained_closed : IsClosedImmersion (σ F ≫ d F D h) := by
  let _ : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  let _ : IsClosedImmersion ((σ F ≫ d F D h) ≫ q F D) := by
    rw [retained_over]
    infer_instance
  exact IsClosedImmersion.of_comp _ (q F D)

section Lift

variable [IsLocallyNoetherian (a F D).image] [IsSeparated (terminal.from (a F D).image)]
    [IsClosedImmersion (σ F)] [IsClosedImmersion (σ F ≫ d F D h)]
    (L : ActualMarkedIdealDualLift (σ F) (d F D h))

private abbrev π := actualIdealDualRelativeProj_toBase (σ F ≫ d F D h).ker
private abbrev r := π F D h ≫ q F D

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5500000 in
-- The Cartesian property detects any coincident pair before the component argument.
/-- The geometric marked comparison is finite. In the only potentially
exceptional case it separates the mark and an attachment of the exceptional line. -/
theorem actualForgetOnlyMarkCanonical_lift_geometricFinite
    (m : pullback (p F) (t (K := K)) ⟶ pullback (r F D h) (t (K := K)))
    (hm : m ≫ pullback.fst (r F D h) (t (K := K)) =
      pullback.fst (p F) (t (K := K)) ≫ L.hom)
    (hm' : m ≫ pullback.snd (r F D h) (t (K := K)) =
      pullback.snd (p F) (t (K := K))) : IsFinite m := by
  let _ : Algebra ℂ K := ((algebraMap R K).comp (algebraMap ℂ R)).toAlgebra
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap ℂ K).injective
  let y := t (R := R) (K := K)
  let C := G F (K := K)
  let D' := actualStableCanonicalFiniteFrames_arbitraryBase C
  let c' := d C D' h
  let v := pullback.fst (p F) y
  let u := pullback.fst (r F D h) y
  let w := pullback.snd (r F D h) y
  let _ : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  let _ : IsProper (π F D h) := actualIdealDualRelativeProj_toBase_isProper _
  let _ : IsProper (r F D h) := by unfold r; infer_instance
  let _ : IsProper (m ≫ w) := by rw [hm']; exact C.prestable.proper
  let _ : IsProper m := IsProper.of_comp m w
  let a' := MarkedFamilyIso.refl C.prestable.projection C.prestable.marks
  obtain ⟨b,H,hb⟩ :=
    actualForgetOnlyMarkCanonicalImage_arbitraryBaseChangeOfMarkedIso F D C D' a' h
  have hc : c' ≫ b = v ≫ d F D h := hb.trans (congrArg (· ≫ d F D h) (Category.id_comp v))
  let j := H.lift (u ≫ π F D h) w (by rw [Category.assoc]; exact pullback.condition)
  have he : m ≫ j = c' := by
    apply H.hom_ext
    · rw [Category.assoc, show j ≫ b = u ≫ π F D h from H.lift_fst _ _ _,
        ← Category.assoc, hm, Category.assoc, L.contracts, hc]
    · rw [Category.assoc, show j ≫ q C D' = w from H.lift_snd _ _ _, hm']
      exact (image_over C D' h).symm
  have he' (z z' : C.prestable.curve) (e : m z = m z') : c' z = c' z' := by
    rw [← he]
    exact congrArg j e
  rcases actualCanonicalSimplePole_geometricDichotomy F y D h D' L.B L.pole with
    hi | ⟨A,hx,hA,⟨e⟩⟩
  · let _ : IsIso c' := hi
    let _ : LocallyQuasiFinite m := LocallyQuasiFinite.of_finite_preimage_singleton m fun z => by
      apply Set.Subsingleton.finite
      intro x hx x' hx'
      exact c'.homeomorph.injective (he' x x' ((Set.mem_singleton_iff.mp hx).trans
        (Set.mem_singleton_iff.mp hx').symm))
    exact IsFinite.of_isProper_of_locallyQuasiFinite m
  have _ : IsReduced C.prestable.curve :=
    actualPointedPrestableGeometricFibre_isReduced F.prestable y
  obtain ⟨z,hz,_,hv⟩ := actualSimplePoleComponent_attachment F y L.pole A e
  refine actualProper_isFinite_of_separates_component (p C) (F.prestable.geometricFibres K y)
    m A (fun a b hab => (hA a b).mp (he' a b hab)) hx hz ?_
  let x := σ C (IsLocalRing.closedPoint K)
  have hv' : v z ∈ L.hom ⁻¹ᵁ L.coefficientOpen :=
    L.off_coefficient ((F.prestable.curve.basicOpen_le _) hv)
  have hz' : u (m z) ∈ L.coefficientOpen := by
    rw [← Scheme.Hom.comp_apply, hm]
    exact hv'
  intro hEq
  have hx' : u (m x) ∈ L.coefficientOpen :=
    (congrArg u hEq).symm ▸ hz'
  have hs : σ C ≫ v = y ≫ σ F :=
    cartesianMarks_fst (p F) y F.prestable.marks F.prestable.section_eq 0
  rw [← Scheme.Hom.comp_apply, hm, Scheme.Hom.comp_apply, show v x =
    (y ≫ σ F) (IsLocalRing.closedPoint K) from congrArg
      (fun g : Spec (CommRingCat.of K) ⟶ F.prestable.curve =>
        g (IsLocalRing.closedPoint K)) hs] at hx'
  have ht : y (IsLocalRing.closedPoint K) ∈ (σ F ≫ L.hom) ⁻¹ᵁ L.coefficientOpen := hx'
  rw [L.mark_off_coefficient] at ht
  exact ht

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4200000 in
-- The source projection and the composite to the original ground scheme agree.
/-- Every explicit marked lift for the original canonical contraction is finite. -/
theorem actualForgetOnlyMarkCanonical_lift_isFinite : IsFinite L.hom := by
  let _ : IsProper (p F) := F.prestable.proper
  let _ : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  let _ : IsProper (π F D h) := actualIdealDualRelativeProj_toBase_isProper _
  let _ : IsProper (r F D h) := by unfold r; infer_instance
  have he : L.hom ≫ r F D h = p F := by
    rw [r, ← Category.assoc, L.contracts, image_over]
  apply actualRelativeMap_isFinite_of_geometricBaseChange L.hom he
  intro k _ _ s
  let _ : Algebra R k := (Spec.preimage s).hom.toAlgebra
  have hy : Spec.algebraMap R k = s := Spec.map_preimage s
  rw [← hy]
  exact actualForgetOnlyMarkCanonical_lift_geometricFinite F D h L

end Lift

end WP.AlgebraicGeometry.MarkedCurves
