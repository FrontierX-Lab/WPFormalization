import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePerfectCechBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePowers
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionDivisorFlatCechCover

/-! Positive finite Čech cohomology controls the actual residue-field
lifting of original coefficients of every power of a rank-one line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] {X Y : Scheme.{0}} {L : X.Modules} {m : ℕ}
  {q : X ⟶ Spec (CommRingCat.of R)} [Flat q] [X.IsSeparated]

private abbrev k := IsLocalRing.ResidueField R

variable {p : Y ⟶ Spec (CommRingCat.of (k (R := R)))} {g : Y ⟶ X}
  (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R))))))
  (O : Fin m → X.Opens)
  (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev P (i : Fin m) := g ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u O F) g
private abbrev M (d : ℕ) := actualZariskiGluedLine O (fun i j => u O F i j ^ d)
private abbrev N (d : ℕ) :=
  actualZariskiGluedLine (P (g := g) O) (fun i j => v (g := g) O F i j ^ d)

private abbrev C (d : ℕ) :=
  actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor q).obj (M O F d)) O
private abbrev D (d : ℕ) :=
  actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor p).obj (N (g := g) O F d))
    (P (g := g) O)

private abbrev res {U V : X.Opens} (h : V ≤ U) := (X.presheaf.map (homOfLE h).op).hom

omit [X.IsSeparated] in
private theorem powerDiag (d : ℕ) (i : Fin m) :
    res (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u O F i i ^ d) = 1 := by
  rw [map_pow, actualOpenFrameTransition_diagonal O F i, one_pow]

omit [X.IsSeparated] in
private theorem powerCocycle (d : ℕ) (i j l : Fin m) :
    let W := O i ⊓ (O j ⊓ O l)
    res (show W ≤ O i ⊓ O j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (u O F i j ^ d) * res (show W ≤ O j ⊓ O l from inf_le_right) (u O F j l ^ d) =
      res (show W ≤ O i ⊓ O l from le_inf inf_le_left (inf_le_right.trans inf_le_right))
        (u O F i l ^ d) := by
  dsimp only
  rw [map_pow, map_pow, map_pow, ← mul_pow,
    actualOpenFrameTransition_cocycle O F i j l inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]

omit [IsLocalRing R] in
private theorem cochainFlat (d n : ℕ) (hAff : ∀ i, IsAffineOpen (O i)) :
    Module.Flat R ((C (q := q) O F d).X n) := by
  apply actualFiniteOrderedCechComplex_flat
  intro s _
  let W := ⨅ j, O (s j)
  let hW : IsAffineOpen W := IsAffineOpen.iInf (fun j => hAff (s j))
  let e := actualZariskiGluedLine_restrictFrame O (fun i j => u O F i j ^ d)
    (powerDiag O F d) (powerCocycle O F d) (s 0)
  exact actualGroundFramedAffineSections_flat q hW
    (actualFramedSchemeOpen_restrict (iInf_le (fun j => O (s j)) 0) e)

include H

set_option maxHeartbeats 950000 in
-- The residue model uses the actual pulled power line and coefficient map.
/-- Once the positive ground Čech cohomology is finite and its original
residue complex is exact, actual powered sections lift to the original curve. -/
theorem actualRankOnePowerSections_residueLift_of_orderedCech
    (d : ℕ) (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (hFinite : ∀ n, Module.Finite R
      ((LinearMap.ker ((C (q := q) O F d).d (n + 1) (n + 2)).hom) ⧸
        LinearMap.range (actualCechDifferentialToCycles (C (q := q) O F d) n)))
    (hExact : actualOrderedCechPositiveExact (D (p := p) (g := g) O F d)) :
    Function.Surjective (actualZariskiLinePowerSections_pullback O (u O F) g d) := by
  let : (M O F d).IsLocallyFree := actualZariskiLinePower_locallyFree O F hO d
  let e := (actualZariskiLinePower_pullbackIso O F g hO d).hom
  let τ := actualGroundPullbackSection q p g H.w (M O F d) (N (g := g) O F d) e ⊤
  have hSurj : Function.Surjective τ :=
    actualGroundPullbackTopSections_surjective_of_affineOrderedCech H
      (M O F d) (N (g := g) O F d) e O hO hAff (fun n => cochainFlat O F d n hAff) hFinite hExact
  intro s
  obtain ⟨a, ha⟩ := hSurj s
  refine ⟨a, ?_⟩
  have hCoeff : τ a = actualZariskiLinePowerSections_pullback O (u O F) g d a := by
    apply Subtype.ext
    funext i
    exact actualZariskiLinePower_pullbackIso_adjoint_coefficient O F g hO d a i
  exact hCoeff.symm.trans ha

set_option maxHeartbeats 950000 in
-- The comparison is taken in the same affine frames, degree by degree.
/-- If the maximal ideal is nilpotent, positive exactness on the actual
residue fibre kills the original positive ordered Čech cohomology. -/
theorem actualRankOnePowerSections_orderedCech_positiveSubsingleton_of_nilpotent
    (hNil : IsNilpotent (IsLocalRing.maximalIdeal R))
    (d : ℕ) (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (hExact : actualOrderedCechPositiveExact (D (p := p) (g := g) O F d)) (n : ℕ) :
    Subsingleton ((LinearMap.ker ((C (q := q) O F d).d (n + 1) (n + 2)).hom) ⧸
      LinearMap.range (actualCechDifferentialToCycles (C (q := q) O F d) n)) := by
  let C₀ := C (q := q) O F d
  let D₀ := D (p := p) (g := g) O F d
  let : (M O F d).IsLocallyFree := actualZariskiLinePower_locallyFree O F hO d
  let e := (actualZariskiLinePower_pullbackIso O F g hO d).hom
  let u (j : ℕ) := actualGroundPullbackOrderedCechTensor q p g H.w (M O F d)
    (N (g := g) O F d) e O j
  have hBij (j : ℕ) : Function.Bijective (u j) := by
    apply actualGroundPullbackOrderedCechTensor_bijective
    intro t
    exact actualGroundPullbackSectionTensor_bijective_of_affine H (M O F d)
      (N (g := g) O F d) e _ (IsAffineOpen.iInf (fun i => hAff (t.val i)))
  let δ (j : ℕ) := ((C₀.d j (j + 1)).hom).lTensor (k (R := R))
  have hComm (j : ℕ) (x : _) : u (j + 1) (δ j x) = D₀.d j (j + 1) (u j x) :=
    actualGroundPullbackOrderedCechTensor_differential q p g H.w (M O F d)
      (N (g := g) O F d) e O j x
  refine actualBoundedCech_positiveCohomology_subsingleton_of_nilpotent C₀ hNil m
    (actualFiniteOrderedCechComplex_bounded _ O) (fun j => cochainFlat O F d j hAff) ?_ n
  intro j x
  constructor
  · intro hx
    have hImg : D₀.d (j + 1) (j + 2) (u (j + 1) x) = 0 := by
      rw [← hComm, show δ (j + 1) x = 0 from hx, map_zero]
    obtain ⟨y, hy⟩ := (hExact j _).mp hImg
    obtain ⟨w, hw⟩ := (hBij j).surjective y
    refine ⟨w, (hBij (j + 1)).injective ?_⟩
    rw [show u (j + 1) (δ j w) = _ from hComm j w, hw]
    exact hy
  · rintro ⟨w, rfl⟩
    apply (hBij (j + 2)).injective
    rw [show u (j + 2) (δ (j + 1) (δ j w)) = _ from hComm (j + 1) (δ j w),
      hComm, map_zero]
    exact (hExact j _).mpr ⟨u j w, rfl⟩

/-- A perfect model of the actual ordered complex of a line power provides
the finiteness required for lifting its actual residue sections. -/
theorem actualRankOnePowerSections_orderedCech_positiveFinite_of_finiteProjectiveModel
    (d : ℕ) (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    {A : CochainComplex (ModuleCat.{0} R) ℤ}
    (model : A ⟶ (C (q := q) O F d).extend ComplexShape.embeddingUpNat) [QuasiIso model]
    (b : ℕ) (hBound : ∀ n : ℤ, (b : ℤ) ≤ n → Subsingleton (A.X n))
    (hFinite : ∀ n, Module.Finite R (A.X n)) (hProjective : ∀ n, Module.Projective R (A.X n))
    (hExact : actualOrderedCechPositiveExact (D (p := p) (g := g) O F d)) :
    ∀ n, Module.Finite R
      ((LinearMap.ker ((C (q := q) O F d).d (n + 1) (n + 2)).hom) ⧸
        LinearMap.range (actualCechDifferentialToCycles (C (q := q) O F d) n)) := by
  let : (M O F d).IsLocallyFree := actualZariskiLinePower_locallyFree O F hO d
  let e := (actualZariskiLinePower_pullbackIso O F g hO d).hom
  exact actualGroundOrderedCech_positiveFinite_of_finiteProjectiveModel H
    (M O F d) (N (g := g) O F d) e O hAff (fun n => cochainFlat O F d n hAff)
    model b hBound hFinite hProjective hExact

end WP.AlgebraicGeometry.MarkedCurves
