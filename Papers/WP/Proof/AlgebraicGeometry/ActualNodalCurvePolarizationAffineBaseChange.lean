import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLinePullbackPolarization

/-! Positive section Proj presentations of entire original nodal field
fibres survive arbitrary affine scalar change, over the changed base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents WP.Geometry.Prestable
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K R : Type} [Field K] [CommRing R] {X : Scheme.{0}}

private abbrev O (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev u := linePositivePowerTransitionFamily K 1
private abbrev V := @actualFiniteProjectiveLinePullbackOpen
private abbrev v := @actualFiniteProjectiveLinePullbackTransition

private theorem affineCover (f : X ⟶ projectiveLine K) [IsAffineHom f] (x : X) :
    ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections (V f) (v f) d),
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing (V f) (v f) s) ∧
        x ∈ actualZariskiLinePowerSections_nonvanishing (V f) (v f) s := by
  obtain ⟨d, hd, s, h⟩ := actualZariskiLinePowerSections_affineNonvanishingCover_pullback
    (O (K := K)) (u (K := K)) f (fun y => by
      obtain ⟨a, ha⟩ := actualProjectiveLinePositivePowerSectionRing_hasAffinePositiveCover
        K Nat.zero_lt_one y
      exact ⟨1, Nat.zero_lt_one, a, ha⟩) x
  exact ⟨d, hd, actualZariskiLinePowerSections_pullback (O (K := K)) (u (K := K)) f d s, h⟩

private theorem affineOverlap (f : X ⟶ projectiveLine K) [IsAffineHom f] (i j : Bool) :
    IsAffineOpen ((⊤ : X.Opens) ⊓ (V f i ⊓ V f j)) := by
  rw [top_inf_eq]
  change IsAffineOpen (f ⁻¹ᵁ (O (K := K) i ⊓ O (K := K) j))
  let l := lineStructureMorphism K
  let : IsProper l := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : (projectiveLine K).IsSeparated := ⟨by
    rw [← terminal.comp_from l]
    infer_instance⟩
  exact ((isAffineOpen_opensRange (linePolynomialChart K i)).inf
    (isAffineOpen_opensRange (linePolynomialChart K j))).preimage f

private theorem unitTransition (f : X ⟶ projectiveLine K) (i j : Bool) :
    IsUnit (v f i j) := by
  suffices h : IsUnit (u (K := K) i j) from
    h.map (f.app (O (K := K) i ⊓ O (K := K) j)).hom
  cases i <;> cases j
  · exact isUnit_one
  · exact (Units.isUnit _).map _
  · exact (Units.isUnit _).map _
  · exact isUnit_one

/-- The original proper scheme with an affine map to the actual projective
line is the Proj of that pulled-back line's section ring over its own affine base. -/
theorem exists_actualProjectiveLineAffinePullback_groundProj (f : X ⟶ projectiveLine K)
    [IsAffineHom f] (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] :
    ∃ e : Proj (actualAffineSectionRing_grade p (V f) (v f)) ≅ X,
      e.hom ≫ p = gradedProjToCoefficients (actualAffineSectionRing_grade p (V f) (v f)) := by
  have hPositive : actualZariskiLineSectionProj_hasPositiveCover (V f) (v f) := by
    intro x
    obtain ⟨d, hd, s, _, hs⟩ := affineCover f x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hs
    exact ⟨d, hd, s, i, hi⟩
  let m := actualZariskiLineSectionProj_comparison (V f) (v f) (unitTransition f) hPositive
  let : IsIso m := actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover
    (V f) (v f) (fun i => by
      change IsAffineOpen ((⊤ : X.Opens) ⊓ V f i)
      rw [top_inf_eq]
      exact (isAffineOpen_opensRange (linePolynomialChart K i)).preimage f)
    (affineOverlap f) (unitTransition f) p (affineCover f)
  let a := actualAffineSectionRing_groundProjIso p (V f) (v f)
  have hm : m ≫ gradedProjToCoefficients (actualZariskiLineSectionRing_grade (V f) (v f)) ≫
      Spec.map (CurveGenus.affineGroundConstantsTop p) = p := by
    rw [← Category.assoc, actualZariskiLineSectionProj_comparison_over,
      CurveGenus.affineGroundConstantsTop, Spec.map_comp,
      ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hinv : (asIso m).inv ≫ p =
      gradedProjToCoefficients (actualZariskiLineSectionRing_grade (V f) (v f)) ≫
        Spec.map (CurveGenus.affineGroundConstantsTop p) :=
    (congrArg (fun t => (asIso m).inv ≫ t) hm.symm).trans ((asIso m).inv_hom_id_assoc _)
  refine ⟨a ≪≫ (asIso m).symm, ?_⟩
  change (a.hom ≫ (asIso m).inv) ≫ p = _
  rw [Category.assoc, hinv]
  exact actualAffineSectionRing_groundProjIso_toBase p (V f) (v f)

/-- Every affine scalar change of the actual reduced prestable field fibre
has a positive section Proj presentation over the actual changed base. -/
theorem exists_actualNodalCurve_positiveGroundProj_affineBaseChange
    [IsAlgClosed K] [IsReduced X] {genus : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q genus)
    (b : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) :
    ∃ f : X ⟶ projectiveLine K, f ≫ lineStructureMorphism K = q ∧ IsFinite f ∧
      let p := pullback.snd q b
      let g := pullback.fst q b ≫ f
      ∃ e : Proj (actualAffineSectionRing_grade p (V g) (v g)) ≅ pullback q b,
        e.hom ≫ p = gradedProjToCoefficients (actualAffineSectionRing_grade p (V g) (v g)) := by
  obtain ⟨f, hf, hFinite⟩ := exists_actualNodalCurve_finiteProjectiveLineMap q F
  let : IsFinite f := hFinite
  let : IsProper q := F.proper
  let : IsAffineHom b := inferInstance
  let : IsAffineHom (pullback.fst q b) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback q b).flip
      (by infer_instance)
  let : IsAffineHom (pullback.fst q b ≫ f) := inferInstance
  have h := exists_actualProjectiveLineAffinePullback_groundProj (pullback.fst q b ≫ f)
    (pullback.snd q b)
  exact ⟨f, hf, hFinite, h⟩

end WP.AlgebraicGeometry.MarkedCurves
