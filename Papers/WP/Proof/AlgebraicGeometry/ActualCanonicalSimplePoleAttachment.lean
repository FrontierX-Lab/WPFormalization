import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSimplePoleExceptionalComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionComponentStabilityFromClosedLines
import Papers.WP.Proof.AlgebraicGeometry.ActualCartesianSectionComplements

/-! A normalized pole is nonzero at an attachment of the contracted line.
After subtraction of any regular function it remains nonzero on a retained branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open WP.AlgebraicGeometry WP.Geometry.Prestable WP.Geometry.ComponentStability
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem res_res {X : Scheme.{0}} {U V W : X.Opens} (k : W ≤ V) (h : V ≤ U)
    (z : Γ(X, U)) : openCoefficientRestriction k (openCoefficientRestriction h z) =
      openCoefficientRestriction (k.trans h) z := by
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]

/-- Translation by a regular function preserves the chosen principal part. -/
def ActualMarkSimplePole.subRegular {S X : Scheme.{0}} {σ : S ⟶ X}
    [IsClosedImmersion σ] {W : X.Opens} (s : ActualMarkSimplePole σ W) (r : Γ(X,W)) :
    ActualMarkSimplePole σ W where
  U := s.U
  inside := s.inside
  covers := s.covers
  t := s.t
  regular := s.regular
  generator := s.generator
  basic := s.basic
  a := s.a - openCoefficientRestriction s.inside r
  f := s.f - openCoefficientRestriction inf_le_left r
  pole := by
    rw [map_sub, mul_sub, s.pole, map_add, map_mul, map_add, map_mul,
      map_sub, mul_sub, res_res, res_res, add_sub_assoc]

variable {K : Type} [Field K]

private theorem chart_open (Z : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K))
    (f : Γ(Z, ⊤)) :
    sectionMorphism q f ⁻¹ᵁ PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) =
      Z.basicOpen f := by
  erw [← @basicOpen_eq_of_affine (CommRingCat.of (Polynomial K)) Polynomial.X,
    Scheme.preimage_basicOpen_top]
  have h := congrArg (fun g : CommRingCat.of (Polynomial K) ⟶ Γ(Z, ⊤) => g Polynomial.X)
    (sectionMorphism_coordinates q f)
  change (sectionMorphism q f).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv Polynomial.X) =
      Polynomial.eval₂ (constants q).hom f Polynomial.X at h
  rw [Polynomial.eval₂_X] at h
  rw [h]

private abbrev finiteZero := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) ≫
  linePolynomialChart K true

private theorem pole_zero {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
    (V : Z.Opens) (f : Γ(Z, V)) (e : Z ⟶ projectiveLine K)
    (he : V.ι ≫ e = sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ≫ linePolynomialChart K true)
    (z : Z) (hz : z ∈ V) (hn : z ∉ Z.basicOpen f) :
    e z = finiteZero (IsLocalRing.closedPoint K) := by
  let y : V.toScheme := ⟨z,hz⟩
  let a := sectionMorphism (V.ι ≫ q) (V.topIso.inv f)
  have ha : a y ∉ PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) := by
    intro h
    apply hn
    rw [← V.ι_image_basicOpen_topIso_inv, ← chart_open _ (V.ι ≫ q)]
    exact ⟨y,h,rfl⟩
  have hEval : Set.range (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))) =
      (↑(PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K)) :
        Set (PrimeSpectrum (Polynomial K)))ᶜ := by
    change Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : K))) = _
    rw [range_comap_of_surjective K _ (Polynomial.eval_surjective 0),
      Polynomial.ker_evalRingHom, map_zero, sub_zero, PrimeSpectrum.zeroLocus_span]
    ext p
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, Set.mem_compl_iff]
    change Polynomial.X ∈ p.asIdeal ↔ ¬ p ∈ PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K)
    rw [PrimeSpectrum.mem_basicOpen, not_not]
  obtain ⟨b,hb⟩ := hEval.symm ▸ (show a y ∈
    (↑(PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K)) :
        Set (PrimeSpectrum (Polynomial K)))ᶜ from ha)
  change (V.ι ≫ e) y = _
  rw [he]
  change linePolynomialChart K true (a y) = _
  rw [← hb, Subsingleton.elim b (IsLocalRing.closedPoint K)]
  rfl

variable {R : Type} [CommRing R] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev X := F.prestable.curve
private abbrev σ := F.prestable.marks 0
private abbrev C := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection
private abbrev v := pullback.fst F.prestable.projection y
private abbrev τ := (cartesianStableFamily F y).prestable.marks 0
private abbrev x := τ F y (IsLocalRing.closedPoint K)
private abbrev ν (A : IrreducibleComponent (C F y)) := actualReducedCurveComponentι A
private abbrev i (A : IrreducibleComponent (C F y)) := ν F y A ≫ v F y

variable [IsAlgClosed K] {W : (X F).Opens}
    (s : @ActualMarkSimplePole _ _ (σ F) (stableMarked_section_isClosedImmersion F 0) W)
    (A : IrreducibleComponent (C F y))

set_option maxHeartbeats 2400000 in
-- The three special points bound rules out the two chart origins as the entire special set.
/-- The pole is nonzero at a genuine attachment of the contracted component. -/
theorem actualSimplePoleComponent_attachment (L : ActualSimplePoleComponentIso F y s A) :
    letI := stableMarked_section_isClosedImmersion F 0
    ∃ z : C F y, z ∈ A.val ∧ z ∈ otherComponentSet A.val ∧
      v F y z ∈ (X F).basicOpen s.f := by
  let : IsClosedImmersion (σ F) := stableMarked_section_isClosedImmersion F 0
  let : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let T := (cartesianStableFamily F y).prestable.marks
  let : Finite (MarkedFamilyIso (q F y) (q F y) T T) := F.stable K y
  let j := L.iso.inv ≫ ν F y A
  let : IsClosedImmersion j := by unfold j; infer_instance
  have he : j ≫ q F y = lineStructureMorphism K := by
    rw [show j = _ from rfl, Category.assoc, ← L.ground, Iso.inv_hom_id_assoc]
  have hR : Set.range j = A.val := by
    change Set.range (ν F y A ∘ L.iso.inv) = _
    rw [Set.range_comp, L.iso.inv.surjective.range_eq, Set.image_univ, ν,
      actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  have hC := actualClosedLineComponent_specialPoints_ge_three (q F y)
    (F.prestable.geometricFibres K y) T (cartesianStableFamily F y).prestable.section_eq
    A.val A.property j he hR
  let k := IsLocalRing.closedPoint K
  let m := L.iso.hom (L.j k)
  let n := finiteZero k
  have hZ : ¬ componentSpecialSet T A.val j ⊆ ({m,n} : Set (projectiveLine K)) := by
    intro h
    have hh := hC.trans ((Set.encard_mono h).trans (Set.encard_insert_le {n} m))
    rw [Set.encard_singleton] at hh
    norm_num at hh
  obtain ⟨z,hz,hn⟩ := Set.not_subset.mp hZ
  have hm : j z ∉ markedSet T := by
    rintro ⟨l,b,hb⟩
    rw [Subsingleton.elim l 0, Subsingleton.elim b k] at hb
    have hm : j m = j z := by
      change ((L.j ≫ L.iso.hom) ≫ L.iso.inv ≫ ν F y A) k = _
      rw [Category.assoc, Iso.hom_inv_id_assoc, L.mark]
      exact hb
    exact hn (Or.inl (j.isClosedEmbedding.injective hm).symm)
  have ho : j z ∈ otherComponentSet A.val := hz.resolve_left hm
  refine ⟨j z,hR ▸ Set.mem_range_self z,ho,?_⟩
  let t := L.iso.inv z
  have ht : t ∈ i F y A ⁻¹ᵁ (W ⊓ actualSectionComplement (σ F)) := by
    refine ⟨show t ∈ i F y A ⁻¹ᵁ W from L.inside.symm ▸ Opens.mem_top _,?_⟩
    intro h
    have hu : Set.range (τ F y) = v F y ⁻¹' Set.range (σ F) :=
      actualCartesianMark_range F.prestable.projection y F.prestable.marks F.prestable.section_eq 0
    exact hm ⟨0, hu.symm ▸ (show j z ∈ v F y ⁻¹' Set.range (σ F) from h)⟩
  by_contra h
  have hu : t ∉ (actualReducedCurveComponent A).basicOpen
      ((i F y A).app (W ⊓ actualSectionComplement (σ F)) s.f) := by
    rw [← Scheme.preimage_basicOpen]
    exact h
  have hp := pole_zero (ν F y A ≫ q F y) _ _ L.iso.hom L.formula t ht hu
  have ht' : L.iso.hom t = z := congrArg (fun f => f z) L.iso.inv_hom_id
  exact hn (Or.inr (ht'.symm.trans hp))

private theorem outside {Z : Scheme.{0}} {A : IrreducibleComponent Z} {z : Z}
    (hz : z ∈ otherComponentSet A.val) {U : Z.Opens} (hu : z ∈ U) :
    ∃ w : Z, w ∉ A.val ∧ w ∈ U := by
  obtain ⟨B,hB,hBA,hzB⟩ := hz
  let w := hB.1.genericPoint
  have hw : IsGenericPoint w B :=
    hB.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hB)
  refine ⟨w,?_,(hw.specializes hzB).mem_open U.isOpen hu⟩
  intro ha
  have h := (hw.mem_closed_set_iff (isClosed_of_mem_irreducibleComponents _ A.property)).mp ha
  exact hBA (Set.Subset.antisymm h (hB.2 A.property.1 h))

set_option maxHeartbeats 1500000 in
-- Apply the geometric result to the translated pole on exactly the same open.
/-- On every fibre through the component, no global regular function
agrees with the normalized pole on the whole retained locus. -/
theorem actualSimplePoleComponent_differs_off_component
    (hx : x F y ∈ A.val) (hi : i F y A ⁻¹ᵁ W = ⊤) (r : Γ(X F, W)) :
    letI := stableMarked_section_isClosedImmersion F 0
    ∃ z : C F y, z ∉ A.val ∧ v F y z ∈ (X F).basicOpen
      (s.f - openCoefficientRestriction
        (inf_le_left : W ⊓ actualSectionComplement (σ F) ≤ W) r) := by
  let : IsClosedImmersion (σ F) := stableMarked_section_isClosedImmersion F 0
  obtain ⟨L⟩ := actualSimplePoleComponentIso_exists F y (s.subRegular r) A hx hi
  obtain ⟨z,_,hz,hz'⟩ := actualSimplePoleComponent_attachment F y (s.subRegular r) A L
  exact outside (A := A) hz (U := v F y ⁻¹ᵁ (X F).basicOpen (s.subRegular r).f) hz'

end WP.AlgebraicGeometry.MarkedCurves
