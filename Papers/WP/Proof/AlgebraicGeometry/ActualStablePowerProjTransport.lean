import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerTwoDegreeDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualPowerProjTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualPowerRatioCover
import Papers.WP.Proof.AlgebraicGeometry.ActualAffinePowerChartMorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexLogarithmicProj
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicMarkedIsoArbitraryBase

/-! Uniform Proj transport on the actual high homogeneous pieces of stable curves. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves

section Charts

variable {R A D B I : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing D] [CommRing B] [Algebra D B]
    {G : ℕ → Submodule R A} {H : ℕ → Submodule D B}
    [GradedAlgebra G] [GradedAlgebra H] {d : ℕ}

/-- Every degree covering the original Proj also covers the Proj of a graded
pullback whose basic opens are the prescribed preimages. -/
theorem actualPowerDegreeCover_pullback (hd : 0 < d)
    (hc : ∀ x : Proj G, ∃ u : G d, x ∈ Proj.basicOpen G u.val)
    (f : G →+*ᵍ H) (p : Proj H ⟶ Proj G) (hp : ActualGradedChartMorphism f p) :
    ∀ y : Proj H, ∃ v : H d, y ∈ Proj.basicOpen H v.val := by
  intro y
  obtain ⟨u, hu⟩ := hc (p y)
  refine ⟨⟨f u.val, f.map_mem u.property⟩, ?_⟩
  change y ∈ Proj.basicOpen H (f u.val)
  rw [← hp.opens u.val u.property hd]
  exact hu

/-- The same degree cover is obtained using any generators of that piece. -/
theorem actualPowerDegreeCover_of_span (s : I → G d)
    (hc : ∀ x : Proj G, ∃ u : G d, x ∈ Proj.basicOpen G u.val)
    (hs : Submodule.span R (Set.range fun i => (s i).val) = G d) :
    ∀ x : Proj G, ∃ i, x ∈ Proj.basicOpen G (s i).val := by
  intro x
  obtain ⟨u, hu⟩ := hc x
  let P := (show ProjectiveSpectrum G from x).asHomogeneousIdeal.toIdeal
  by_contra! h
  have hm : G d ≤ P.restrictScalars R := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_contra hi
    exact h i hi
  exact hu (hm u.property)

/-- The bounds only depend on the two source rings and a generating list in
the first degree. They are independent of every parameter algebra. -/
theorem exists_actualPowerProjTransport_of_largeDegree
    [CompactSpace (Proj G)] [LocallyOfFiniteType (gradedProjToCoefficients G)]
    [CompactSpace (Proj H)] [LocallyOfFiniteType (gradedProjToCoefficients H)] :
    ∃ N : ℕ, ∀ l, N ≤ l →
      ∃ (I : Type) (_ : Fintype I) (s : I → G l.factorial),
      (∀ x : Proj G, ∃ i, x ∈ Proj.basicOpen G (s i).val) ∧
      (∀ i, actualPowerRatioGenerates (s i).property) ∧
      ∀ (r : ℕ) (u : Fin r → G l.factorial), ∃ k, ∀ m : ℕ, k ≤ m →
        ∀ {T C : Type} [CommRing T] [Algebra R T] [CommRing C] [Algebra T C] [Algebra R C]
          [IsScalarTower R T C] {J : ℕ → Submodule T C} [GradedAlgebra J]
          (f : H →+*ᵍ J) (q : Proj J ⟶ Proj H), ActualGradedChartMorphism f q →
          ∀ (v : G l.factorial → J l.factorial)
            (w : G (m • l.factorial) → J (m • l.factorial)),
            actualPowerTestsDetect v w →
            Submodule.span T (Set.range fun i => (v (u i)).val) = J l.factorial →
            ∃ p : Proj J ⟶ Proj G, p ≫ gradedProjToCoefficients G =
              gradedProjToCoefficients J ≫ Spec.algebraMap R T ∧
              actualPowerChartFormula (Nat.factorial_pos l) (algebraMap R T) s v p := by
  obtain ⟨n₁, h₁⟩ := exists_actualPowerRatioCover G
  obtain ⟨n₂, h₂⟩ := exists_actualPowerRatioCover H
  refine ⟨max n₁ n₂, ?_⟩
  intro l hl
  obtain ⟨I, hI, s, hs, hgen⟩ := h₁ l (le_trans (le_max_left _ _) hl)
  obtain ⟨I', _, t, ht, _⟩ := h₂ l (le_trans (le_max_right _ _) hl)
  refine ⟨I, hI, s, hs, fun i => actualPowerRatioGenerates_of_surjective
    (s i).property (hgen i), ?_⟩
  intro r u
  obtain ⟨k, hk⟩ := exists_actualPowerProjTransport (Nat.factorial_pos l) s u hs hgen
  refine ⟨k, ?_⟩
  intro m hm T C _ _ _ _ _ _ J _ f q hq v w hdet hspan
  refine hk m hm v w hdet (actualPowerDegreeCover_of_span (fun i => v (u i)) ?_ hspan)
  apply actualPowerDegreeCover_pullback (Nat.factorial_pos l) _ f q hq
  intro x
  obtain ⟨i, hi⟩ := ht x
  exact ⟨t i, hi⟩

end Charts

section Logarithmic

open CategoryTheory.Limits TopologicalSpace

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(F.prestable.curve, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev hu (i j : Fin A.size) := (actualOpenFrameTransition (O F A) A.frame i j).isUnit
private abbrev positive := actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A

private theorem covers (h : positive F A) :
    actualZariskiLineSectionProj_hasPositiveCover (O F A) (u F A) := by
  intro x
  obtain ⟨d, hd, s, _, hx⟩ := h x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨d, hd, s, i, hi⟩

private theorem comparisonIso (h : positive F A) :
    IsIso (actualZariskiLineSectionProj_comparison (O F A) (u F A) (hu F A) (covers F A h)) := by
  let : IsProper (q F) := F.prestable.proper
  let : F.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  exact actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover (O F A) (u F A)
    (fun i => by
      change IsAffineOpen ((⊤ : F.prestable.curve.Opens) ⊓ O F A i)
      rw [top_inf_eq]
      exact (A.opens i).property)
    (fun i j => by
      change IsAffineOpen ((⊤ : F.prestable.curve.Opens) ⊓ (O F A i ⊓ O F A j))
      rw [top_inf_eq]
      exact (A.opens i).property.inf (A.opens j).property)
    (hu F A) (q F) h

variable (T : Type) [CommRing T] [Algebra R T]

private abbrev Y := cartesianStableFamily F (Spec.algebraMap R T)
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "piece" => actualStablePowerPiece

private theorem projectionWitness
    (h : positive F (C F)) (h' : positive (Y F T) (C (Y F T))) :
    ∃ (φ : piece F →+*ᵍ piece (Y F T)) (p : Proj (piece (Y F T)) ⟶ Proj (piece F)),
      ActualGradedChartMorphism φ p := by
  let b := Spec.algebraMap R T
  let f := pullback.fst (q F) b
  let G := Y F T
  let D := C G
  let E := C F
  let : IsIso (actualZariskiLineSectionProj_comparison (O G D) (u G D) (hu G D)
    (covers G D h')) := comparisonIso G D h'
  obtain ⟨φ, _, hc⟩ := exists_actualPowerChartMorphism_arbitraryFrames (q F) (q G) f
    (O F E) E.frame (O G D) D.frame
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F b)
    E.covers D.covers (covers F E h) (covers G D h')
  exact ⟨φ, _, hc⟩

variable [Algebra ℂ R]

private theorem pieceProper (hRange : 2 < 2 * g + n) :
    IsProper (gradedProjToCoefficients (piece F)) := by
  let hF := actualStableComplexLogarithmicProj_affinePositiveCover F (C F) hRange
  let : IsProper F.prestable.projection := F.prestable.proper
  rw [← actualStableLogarithmicGroundProj_reconstruction_over_arbitraryBase F (C F) hF]
  infer_instance

/-- For the two original stable families choose all chart and auxiliary degree
bounds before choosing any parameter algebra. The two-degree detection criterion
and generation in the first degree then give an actual relative Proj morphism. -/
theorem exists_actualStablePowerProjTransport
    (H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (hRange : 2 < 2 * g + n) :
    ∃ N : ℕ, ∀ l, N ≤ l →
      ∃ (I : Type) (_ : Fintype I) (s : I → piece F l.factorial),
      (∀ x : Proj (piece F), ∃ i, x ∈ Proj.basicOpen (piece F) (s i).val) ∧
      (∀ i, actualPowerRatioGenerates (s i).property) ∧
      ∀ (r : ℕ) (u : Fin r → piece F l.factorial), ∃ k, ∀ m : ℕ, k ≤ m →
        ∀ (D : Type) [CommRing D] [Algebra R D],
          let Z := cartesianStableFamily H (Spec.algebraMap R D)
          ∀ [Algebra R (ringOf Z)] [IsScalarTower R D (ringOf Z)]
            (v : piece F l.factorial → piece Z l.factorial)
            (w : piece F (m • l.factorial) → piece Z (m • l.factorial)),
            actualPowerTestsDetect (A := ringOf F) (B := ringOf Z)
              (G := piece F) (H := piece Z) v w →
            Submodule.span D (Set.range fun i => (v (u i)).val) = piece Z l.factorial →
            ∃ p : Proj (piece Z) ⟶ Proj (piece F), p ≫ gradedProjToCoefficients (piece F) =
              gradedProjToCoefficients (piece Z) ≫ Spec.algebraMap R D ∧
              actualPowerChartFormula (Nat.factorial_pos l) (algebraMap R D) s v p := by
  let : IsProper (gradedProjToCoefficients (piece F)) := pieceProper F hRange
  let : IsProper (gradedProjToCoefficients (piece H)) := pieceProper H hRange
  let : CompactSpace (Proj (piece F)) :=
    QuasiCompact.compactSpace_of_compactSpace (gradedProjToCoefficients (piece F))
  let : CompactSpace (Proj (piece H)) :=
    QuasiCompact.compactSpace_of_compactSpace (gradedProjToCoefficients (piece H))
  obtain ⟨N, hN⟩ := exists_actualPowerProjTransport_of_largeDegree
    (G := piece F) (H := piece H)
  refine ⟨N, ?_⟩
  intro l hl
  obtain ⟨I, hI, s, hs, hg, hu⟩ := hN l hl
  refine ⟨I, hI, s, hs, hg, ?_⟩
  intro r u
  obtain ⟨k, hk⟩ := hu r u
  refine ⟨k, ?_⟩
  intro m hm D _ _
  dsimp only
  intro _ _ v w hdet hspan
  let hH := actualStableComplexLogarithmicProj_affinePositiveCover H (C H) hRange
  let hZ := actualStableLogarithmicProj_affinePositiveCover_pullback_arbitraryBase
    H (C H) (Spec.algebraMap R D) (C (Y H D)) hH
  obtain ⟨φ, q, hq⟩ := projectionWitness H D hH hZ
  exact hk m hm φ q hq v w hdet hspan

private theorem relativeLift {X Y A B U V : Scheme.{0}}
    (f : X ⟶ A) (g : Y ⟶ A) (t : B ⟶ A)
    (p : U ⟶ A) (q : V ⟶ B)
    (i : U ≅ X) (j : V ≅ pullback g t)
    (hi : i.hom ≫ f = p) (hj : j.hom ≫ pullback.snd g t = q)
    (a : V ⟶ U) (ha : a ≫ p = q ≫ t) :
    ∃ b : pullback g t ⟶ pullback f t,
      b ≫ pullback.snd f t = pullback.snd g t ∧
      b ≫ pullback.fst f t = j.inv ≫ a ≫ i.hom := by
  have hb : (j.inv ≫ a ≫ i.hom) ≫ f = pullback.snd g t ≫ t := by
    rw [Category.assoc, Category.assoc, hi, ha, ← hj, Category.assoc j.hom,
      Iso.inv_hom_id_assoc]
  exact ⟨pullback.lift _ _ hb, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩

local notation "recn" => actualStableLogarithmicGroundProj_reconstruction_arbitraryBase
local notation "pos" => actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase

omit [Algebra ℂ R] in
/-- Reconstruct the underlying map of the two original curves over the parameter
base, with its first projection specified for comparison on each marked test. -/
theorem exists_actualStablePowerRelativeMapOfProj
    (H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (D : Type) [CommRing D] [Algebra R D]
    (hF : pos F (C F))
    (hZ : pos (cartesianStableFamily H (Spec.algebraMap R D))
      (C (cartesianStableFamily H (Spec.algebraMap R D))))
    (p : Proj (piece (cartesianStableFamily H (Spec.algebraMap R D))) ⟶ Proj (piece F))
    (hp : p ≫ gradedProjToCoefficients (piece F) =
      gradedProjToCoefficients (piece (cartesianStableFamily H (Spec.algebraMap R D))) ≫
        Spec.algebraMap R D) :
    let t := Spec.algebraMap R D
    let Z := cartesianStableFamily H t
    ∃ b : pullback H.prestable.projection t ⟶ pullback F.prestable.projection t,
      b ≫ pullback.snd F.prestable.projection t = pullback.snd H.prestable.projection t ∧
      b ≫ pullback.fst F.prestable.projection t =
        (recn Z (C Z) hZ).inv ≫ p ≫ (recn F (C F) hF).hom := by
  intro t Z
  exact relativeLift F.prestable.projection H.prestable.projection t _ _
    (recn F (C F) hF) (recn Z (C Z) hZ)
    (actualStableLogarithmicGroundProj_reconstruction_over_arbitraryBase F (C F) hF)
    (actualStableLogarithmicGroundProj_reconstruction_over_arbitraryBase Z (C Z) hZ) p hp

end Logarithmic

end WP.AlgebraicGeometry.MarkedCurves
