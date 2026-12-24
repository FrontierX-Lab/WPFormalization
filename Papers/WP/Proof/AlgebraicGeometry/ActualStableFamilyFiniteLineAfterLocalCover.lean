import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricUnitPoleColumns
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePoleTupleLift
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestablePoleDirections
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectionPoleReducedBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectionPoleCechDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePoleAffineEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableExclusiveFiniteLine

/-! Solving the simultaneous pole equations on the actual family carrying the lifted tuple. -/

noncomputable section

namespace WP.AlgebraicGeometry.MarkedCurves

section StablePoleSectionsFromSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.Prestable WP.Geometry.ProjectiveLineSpecialPoints
open WP.AlgebraicGeometry.CurveGenus

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g n r : ℕ}
  (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
  (s : Fin r → (Spec (CommRingCat.of R) ⟶ F.curve))
  (hs : ∀ i, s i ≫ F.projection = 𝟙 _)
  {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of K)) (h : Y ⟶ F.curve)
  (a : Fin r → (Spec (CommRingCat.of K) ⟶ Y))
  (ha : ∀ i, a i ≫ p = 𝟙 _)

private abbrev b := Spec.map (CommRingCat.ofHom (algebraMap R K))
private abbrev X := F.curve

variable (H : IsPullback h p F.projection (b (R := R) (K := K)))
  (Hmark : ∀ i, IsPullback (b (R := R) (K := K)) (a i) (s i) h)

include Hmark ha

private theorem markResidue [∀ i, IsClosedImmersion (s i)] {U : (X F).Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (i : V ≤ h ⁻¹ᵁ U)
    (t : Γ(X F, U)) (ht : t = 1 ∨ ∃ k, (s k).ker.ideal ⟨U, hU⟩ = Ideal.span {t})
    (y : Γ(Y, V)) :
    ∃ c : K, actualPoleRestrict i (h.app U t) ∣ y - affineGroundConstants p V c := by
  rcases ht with ht | ⟨k, hk⟩
  · refine ⟨0, ?_⟩
    rw [ht, map_one, map_one]
    exact one_dvd _
  · exact actualPulledPrincipalMark_affineResidues p (s k) (b (R := R) (K := K)) h
      (a k) (ha k) (Hmark k) hU hV i t hk y

variable [Algebra ℚ R] [IsLocalRing R] [IsNoetherianRing R]
  [Algebra (IsLocalRing.ResidueField R) K] [IsScalarTower R (IsLocalRing.ResidueField R) K]

include H

set_option maxHeartbeats 3700000 in
-- All scalar restriction, actual section ideals and ordered cycles are compared on the fixed fibre.
/-- The same tuple that supports the geometric numerator basis gives a simultaneous
double pole on every lifted section. Both the open and closed loci meet every component
in the literal geometric fibre used to test finiteness of the resulting map. -/
theorem exists_actualPrestablePoleSectionsFromSupport (k₀ : Fin r)
    (hsep : Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j)))
    (hsm : ∀ i, Nonempty (SmoothSectionNeighbourhood F.projection (s i)))
    (f : Y ⟶ projectiveLine K) [IsFinite f] [Flat f] (hf : f ≫ lineStructureMorphism K = p)
    (D : Finset K) (hD : D.Nonempty)
    (hred : ∀ c ∈ D, IsReduced (pullback f (affinePoint K c)))
    (hnum : ActualProjectionPoleNumeratorBasis p f D g)
    (hpoints : Set.range (fun i => a i (IsLocalRing.closedPoint K)) =
      actualProjectionPoleSupport f D) :
    letI : ∀ i, IsClosedImmersion (s i) := actualPrestableAuxiliaryPole_closed F s hs
    let B := actualExclusivePoleComplement s
    let ρ := b (R := R) (K := K)
    ∃ (m : ℕ) (U : Fin m → (X F).Opens) (t : ∀ i, Γ(X F, U i)) (l : Γ(X F, B)),
      iSup U = ⊤ ∧ (∀ i j, i ≠ j → U i ⊓ U j ≤ B) ∧
      (∀ i, (X F).basicOpen (t i) = U i ⊓ B) ∧
      (∀ i, ∃ x : Γ(X F, U i),
        actualPoleRestrict (show U i ⊓ B ≤ U i from inf_le_left) (t i) ^ 2 *
          actualPoleRestrict inf_le_right l = actualPoleRestrict inf_le_left (1 + t i * x)) ∧
      ∀ Z ∈ irreducibleComponents ↥(pullback F.projection ρ : Scheme.{0}),
        ∃ x ∈ Z, ∃ y ∈ Z, pullback.fst F.projection ρ x ∈ B ∧
          pullback.fst F.projection ρ y ∉ B := by
  let q := F.projection
  let ρ := b (R := R) (K := K)
  let : IsProper q := F.proper
  let : (X F).IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let : IsProper p := MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
  let : Y.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian Y := ⟨⟩
  let : GeometricallyReduced q := F.reduced
  let : IsReduced Y := GeometricallyReduced.geometrically_isReduced ρ h p H
  let : IsAffineHom h := MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  let : ∀ i, IsClosedImmersion (s i) := actualPrestableAuxiliaryPole_closed F s hs
  let B := actualExclusivePoleComplement s
  let B' := h ⁻¹ᵁ B
  let : QuasiCompact B'.ι := inferInstance
  have hB : (B' : Set Y)ᶜ = actualProjectionPoleSupport f D := by
    change (h ⁻¹' (⋃ i, Set.range (s i))ᶜ)ᶜ = _
    rw [Set.preimage_compl, compl_compl, actualPoleTuple_preimage_support ρ h a s Hmark, hpoints]
  obtain ⟨m, U, t, hAff, hU, hOff, hbasic, heq⟩ :=
    exists_actualPrestableAuxiliaryPoleCover F s hs hsep hsm
  let V (i : Fin m) := h ⁻¹ᵁ U i
  let T (i : Fin m) := h.app (U i) (t i)
  let A := f ⁻¹ᵁ (linePolynomialChart K false).opensRange
  have hAff' (i) : IsAffineOpen (V i ⊓ A) :=
    ((hAff i).preimage h).inf ((isAffineOpen_opensRange (linePolynomialChart K false)).preimage f)
  let d := actualProjectionPoleDenominator p f D
  have hd := actualProjectionPoleDenominator_off p f D B' hB hf
  obtain ⟨basis, w, u, x, hw, hu, hx⟩ := hnum
  have hz (i : Fin g) := exists_actualProjectionPoleResidueRow p f V B' d (x i)
    (w i) u hu (hx i) hd (actualProjectionPoleSupport_first_union f D B' hB) T
    (actualPulledPoleEquation_basicOpen h U B t hbasic) hAff'
    (fun j => actualProjectionPoleDenominator_isRadical p f hf (hAff' j) inf_le_right D hred)
    (fun j => markResidue F s p h a ha Hmark (hAff j) (hAff' j) inf_le_left (t j) (heq j))
    (actualGeometricSimplePoleSum F U B t hbasic K p h)
    (actualGeometricPoleRow_clears q p h U B t hbasic)
  obtain ⟨l, hl⟩ := exists_actualPrestableDoublePoles_of_projectionResidues F
    U B hOff t hbasic K p h H hAff f (s k₀) (hs k₀) hU
    (actualProjectionPoleSupport_complement_dense f D B' hB.le) basis w hw u d hu hd x hx hz
  exact ⟨m, U, t, l, hU, hOff, hbasic, hl,
    actualPoleComponentTest_of_cartesian q ρ h p H B
      (actualProjectionPoleSupport_component_test f D B' hB hD)⟩

end StablePoleSectionsFromSupport

section StableFamilyFiniteLineAfterLocalCover

/-! A finite map to the relative projective line after one faithfully flat local cover. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.RelativeP1 WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.RelativeP1

variable {R : Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R] [IsNoetherianRing R]
  {g n : ℕ} (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)

private abbrev S (R : Type) [CommRing R] := Spec (CommRingCat.of R)
private abbrev q := F.projection
private abbrev z := IsLocalRing.closedPoint R
private abbrev k := (S R).residueField (z (R := R))
private abbrev mark {K : Type} [Field K] (b : S K ⟶ S R) :=
  cartesianMarks (q F) b F.marks F.section_eq

set_option maxHeartbeats 4900000 in
-- Retain the chosen original geometric fibre through the relative finite power and its stalk.
/-- Over a Noetherian local rational algebra, a faithfully flat Noetherian local
base change of the original prestable family has a finite map to the relative line.
The auxiliary pole sections are lifted together from one actual geometric fibre. -/
theorem exists_actualPrestableFiniteLine_after_localCover :
    ∃ (A : CommRingCat.{0}) (_ : IsLocalRing A) (t : Spec A ⟶ S R),
      IsNoetherianRing A ∧ (Spec.preimage t).hom.FaithfullyFlat ∧
      let ρ := (((Spec.preimage t).hom.comp (algebraMap ℚ R)).comp
        (Polynomial.evalRingHom (0 : ℚ)))
      ∃ e : pullback (q F) t ⟶ Line ℚ A ρ,
        IsFinite e ∧ e ≫ toBase ℚ A ρ = pullback.snd (q F) t := by
  let y := z (R := R)
  let k₀ := k (R := R)
  let a₀ := (S R).fromSpecResidueField y
  let : CharZero k₀ := charZero_of_injective_ringHom
    (((Spec.preimage a₀).hom.comp (algebraMap ℚ R)).injective)
  let K := AlgebraicClosure k₀
  let b := Spec.map (CommRingCat.ofHom (algebraMap k₀ K)) ≫ a₀
  let p := pullback.snd (q F) b
  let Y := pullback (q F) b
  let j := pullback.fst (q F) b
  let v := IsLocalRing.closedPoint K
  have hb : b v = y := (S R).fromSpecResidueField_apply y _
  let : LocallyOfFinitePresentation (q F) := F.lfp
  let : LocallyOfFinitePresentation p := inferInstanceAs (LocallyOfFinitePresentation
    (pullback.snd (q F) b))
  let : GeometricallyConnected (q F) := F.connected
  let : ConnectedSpace Y := GeometricallyConnected.geometrically_connectedSpace b j p
    (IsPullback.of_hasPullback (q F) b)
  let : GeometricallyReduced (q F) := F.reduced
  let : IsReduced Y := GeometricallyReduced.geometrically_isReduced b j p
    (IsPullback.of_hasPullback (q F) b)
  let T := ((j ⁻¹ᵁ (q F).smoothLocus : Y.Opens) : Set Y)ᶜ ∪
    Set.range (fun i => mark F b i v)
  have hT : T.Finite :=
    (actualPrestableGeometricFibre_outsideRelativeSmooth_finite F y K).union
      (Set.finite_range _)
  obtain ⟨f, hfin, D, hf, hflat, hD, hred, hgood, hnum⟩ :=
    exists_actualProjectionPoleNumeratorBasis p (F.geometricFibres K b) T hT
  let : IsFinite f := hfin
  let : Flat f := hflat
  obtain ⟨r, a, ha, hsep, hpoints, hmeet⟩ :=
    exists_actualProjectionPoleSupport_sections p f hf D hD
  have hgood' (i : Fin r) : a i v ∉ T := (hgood (hpoints ▸ Set.mem_range_self i)).2
  have hav (i : Fin r) (j : Fin n) : a i v ≠ mark F b j v := by
    intro h
    exact hgood' i (Or.inr ⟨j, h.symm⟩)
  have hsm (i : Fin r) : j (a i v) ∈ (q F).smoothLocus :=
    not_not.mp fun h₀ => hgood' i (Or.inl h₀)
  obtain ⟨A, Alocal, t, w, s, Anoeth, hff, wlocal, hwt, hs, hss, _, hsv⟩ :=
    exists_actualSimultaneousPrestableSmoothMarks F b hb a ha hsep hav hsm
  let : IsLocalRing A := Alocal
  let : IsNoetherianRing A := Anoeth
  let : IsLocalHom w.hom := wlocal
  let : Algebra ℚ A := ((Spec.preimage t).hom.comp (algebraMap ℚ R)).toAlgebra
  let : Algebra A K := w.hom.toAlgebra
  let : Algebra (IsLocalRing.ResidueField A) K := (IsLocalRing.ResidueField.lift w.hom).toAlgebra
  let : IsScalarTower A (IsLocalRing.ResidueField A) K :=
    IsScalarTower.of_algebraMap_eq' (IsLocalRing.ResidueField.lift_comp_residue w.hom).symm
  obtain ⟨h, H, Hmark⟩ := exists_actualPoleTuple_cartesian (q F) b t (Spec.map w) hwt
    a ha s hs
  let G := cartesianPrestableFamily F t
  let x := Classical.choice (inferInstance : Nonempty Y)
  obtain ⟨j₀, _⟩ :=
    hmeet (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x)
  obtain ⟨m, U, θ, l, hU, hOff, hbasic, hdouble, hMeets⟩ :=
    exists_actualPrestablePoleSectionsFromSupport G s (fun i => (hs i).1) p h a ha H Hmark j₀
      hss hsv f hf D hD hred hnum hpoints
  obtain ⟨_, e, he, hef, _⟩ :=
    exists_actualPrestableExclusiveFiniteLine G U _ K hU hOff θ hbasic l hdouble hMeets
  exact ⟨A, Alocal, t, Anoeth, hff, e, hef, he⟩

end StableFamilyFiniteLineAfterLocalCover

section StableSpecialization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

/-- The same finite relative line on the original stable family, by forgetting stability. -/
theorem exists_actualStableFiniteLine_after_localCover
    {R : Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R] [IsNoetherianRing R]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) :
    ∃ (A : CommRingCat.{0}) (_ : IsLocalRing A) (t : Spec A ⟶ Spec (CommRingCat.of R)),
      IsNoetherianRing A ∧ (Spec.preimage t).hom.FaithfullyFlat ∧
      let ρ := (((Spec.preimage t).hom.comp (algebraMap ℚ R)).comp
        (Polynomial.evalRingHom (0 : ℚ)))
      ∃ e : pullback F.prestable.projection t ⟶ Line ℚ A ρ,
        IsFinite e ∧ e ≫ toBase ℚ A ρ = pullback.snd F.prestable.projection t :=
  exists_actualPrestableFiniteLine_after_localCover F.prestable

end StableSpecialization

end WP.AlgebraicGeometry.MarkedCurves
