import Papers.WP.Proof.AlgebraicGeometry.ActualStablePoleAffineEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectionPoleSupportAndResidues
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSchemeThreePointRigidity
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSimplePrincipalPartBasis

/-! The common first-chart denominator cuts a reduced divisor on every affine subopen. -/

noncomputable section

namespace WP.AlgebraicGeometry.MarkedCurves

section ProjectionPoleReducedDenominator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.OriginalMarkedCartier WP.Geometry.ProjectiveLineSpecialPoints
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K] {X : Scheme.{0}}

private abbrev j (K : Type) [Field K] := linePolynomialChart K false
private abbrev O (K : Type) [Field K] := (j K).opensRange
private abbrev coord (a : K) :=
  linePositivePowerChartCoordinate K false -
    affineGroundConstants (lineStructureMorphism K) (O K) a

private theorem affinePoint_closed (a : K) : IsClosedImmersion (affinePoint K a) := by
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  have he : affinePoint K a ≫ lineStructureMorphism K = 𝟙 _ := by
    change (Spec.map (CommRingCat.ofHom (aeval a).toRingHom) ≫ j K) ≫
      lineStructureMorphism K = _
    rw [Category.assoc, linePolynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact aeval_C _ r
  let : IsClosedImmersion (affinePoint K a ≫ lineStructureMorphism K) := by
    rw [he]
    infer_instance
  exact IsClosedImmersion.of_comp (affinePoint K a) (lineStructureMorphism K)

set_option maxHeartbeats 1350000 in
-- Compare the actual closed immersion with the polynomial evaluation in its original chart.
private theorem pointIdeal (a : K) [IsClosedImmersion (affinePoint K a)] :
    (affinePoint K a).ker.ideal ⟨O K, isAffineOpen_opensRange (j K)⟩ =
      Ideal.span {coord a} := by
  let e := Spec.map (CommRingCat.ofHom (evalRingHom a))
  have h : affinePoint K a = e ≫ j K := rfl
  have hs : Set.range (affinePoint K a) ⊆ Set.range (j K) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨e y, rfl⟩
  have H := IsOpenImmersion.isPullback_lift_id (affinePoint K a) (j K) hs
  have he : IsOpenImmersion.lift (j K) (affinePoint K a) hs = e :=
    (cancel_mono (j K)).mp ((IsOpenImmersion.lift_fac _ _ _).trans h)
  rw [he] at H
  have hc : (affinePoint K a).ker.comap (j K) = e.ker := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
      ← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
  apply (actualAffinePrincipalIdeal_on_image _ (j K) _ _
    (j K).image_top_eq_opensRange.symm (j K).preimage_opensRange.ge _).mp
  rw [hc, ← imageSections_inv]
  have hcoord : (IsOpenImmersion.ΓIsoTop (j K)).inv (coord a) =
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv (Polynomial.X - C a) := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1
    rw [Iso.inv_hom_id_apply]
    exact actualProjectionPole_chart_shifted a
  rw [hcoord, show e = Spec.map (CommRingCat.ofHom (evalRingHom a)) from rfl,
    specMap_kernel_top, CommRingCat.hom_ofHom, Polynomial.ker_evalRingHom]
  exact span_comap_equiv
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).commRingCatIsoToRingEquiv _

variable (q : X ⟶ Spec (CommRingCat.of K)) (f : X ⟶ projectiveLine K)
  (hf : f ≫ lineStructureMorphism K = q)

private abbrev A := f ⁻¹ᵁ O K
private abbrev T := f.app (O K) (linePositivePowerChartCoordinate K false)
private abbrev k (a : K) := actualPoleRestrict (show A f ≤ ⊤ from le_top)
  (WP.Geometry.GroundSections.constants q a)

include hf

set_option maxHeartbeats 1150000 in
-- Use the kernel of the same fibre projection to detect radicality on the chosen subopen.
private theorem oneFactor {V : X.Opens} (hV : IsAffineOpen V) (i : V ≤ A f)
    (a : K) [IsReduced (pullback f (affinePoint K a))] :
    (Ideal.span {actualPoleRestrict i (T f - k q f a)}).IsRadical := by
  let : IsClosedImmersion (affinePoint K a) := affinePoint_closed a
  let σ := pullback.fst f (affinePoint K a)
  have he := actualAffinePrincipalIdeal_comap_appLE f (affinePoint K a).ker
    (isAffineOpen_opensRange (j K)) hV i (coord a) (pointIdeal a)
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion] at he
  have hcoord : f.appLE (O K) V i (coord a) = actualPoleRestrict i (T f - k q f a) :=
    congrArg (actualPoleRestrict i) (actualProjectionPole_pull_coordinate q f hf a)
  rw [hcoord] at he
  rw [← he, Scheme.Hom.ker_apply]
  exact (RingHom.ker_isRadical_iff_reduced_of_surjective (σ.app_surjective V hV)).mpr
    inferInstance

omit hf in
private theorem coprimeFactor {V : X.Opens} (i : V ≤ A f) {a b : K} (hab : a ≠ b) :
    IsCoprime (actualPoleRestrict i (T f - k q f a)) (actualPoleRestrict i (T f - k q f b)) := by
  let r := actualPoleRestrict i
  have hu : IsUnit (r (T f - k q f a) - r (T f - k q f b)) := by
    have hd : T f - k q f a - (T f - k q f b) = k q f (b - a) := by
      dsimp only [k]
      rw [map_sub, map_sub]
      abel
    rw [← map_sub, hd]
    exact (((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab.symm)).map
      (WP.Geometry.GroundSections.constants q).hom).map
        (actualPoleRestrict (show A f ≤ ⊤ from le_top)).hom).map r.hom
  exact ⟨↑hu.unit⁻¹, -↑hu.unit⁻¹, by
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
    exact hu.val_inv_mul⟩

/-- A product over distinct reduced fibres is reduced on each affine subopen,
including subopens missing some or all of the selected fibres. -/
theorem actualProjectionPoleDenominator_isRadical {V : X.Opens} (hV : IsAffineOpen V)
    (i : V ≤ A f) (D : Finset K)
    (hD : ∀ a ∈ D, IsReduced (pullback f (affinePoint K a))) :
    (Ideal.span {actualPoleRestrict i (∏ a ∈ D, (T f - k q f a))}).IsRadical := by
  rw [map_prod, ← Ideal.finset_inf_span_singleton D
    (fun a => actualPoleRestrict i (T f - k q f a)) (fun _ _ _ _ h => coprimeFactor q f i h)]
  intro x hx
  obtain ⟨n, hn⟩ := hx
  rw [Submodule.mem_finsetInf] at hn ⊢
  intro a ha
  let : IsReduced (pullback f (affinePoint K a)) := hD a ha
  exact oneFactor q f hf hV i a ⟨n, hn a ha⟩

end ProjectionPoleReducedDenominator

section ProjectionPoleProductCharts

/-! The chosen finite support, both denominator charts, and the component test. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.GroundSections
open WP.AlgebraicGeometry.ProjectiveH1

variable {K : Type} [Field K] {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of K)) (f : X ⟶ projectiveLine K)

private abbrev O₂ (l : Bool) := f ⁻¹ᵁ (linePolynomialChart K l).opensRange
private abbrev coord₂ (l : Bool) :=
  f.app (linePolynomialChart K l).opensRange (linePositivePowerChartCoordinate K l)
private abbrev k₂ (l : Bool) (a : K) :=
  actualPoleRestrict (show O₂ f l ≤ ⊤ from le_top) (constants q a)

/-- The same homogeneous product is read in the two respective projective coordinates. -/
def actualProjectionPoleDenominator (D : Finset K) : ∀ l, Γ(X, O₂ f l)
  | false => ∏ a ∈ D, (coord₂ f false - k₂ q f false a)
  | true => ∏ a ∈ D, (1 - coord₂ f true * k₂ q f true a)

omit [Field K] in
private theorem mem_product {U : X.Opens} (d : K → Γ(X, U))
    (p : X) (hp : p ∈ U) (D : Finset K) (h : ∀ a ∈ D, p ∈ X.basicOpen (d a)) :
    p ∈ X.basicOpen (∏ a ∈ D, d a) := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Scheme.basicOpen_one] using hp
  | @insert a D ha ih =>
    rw [Finset.prod_insert ha, Scheme.basicOpen_mul]
    exact ⟨h _ (Finset.mem_insert_self _ _),
      ih (fun c hc => h _ (Finset.mem_insert_of_mem hc))⟩

variable (D : Finset K) (B : X.Opens)
  (hB : (B : Set X)ᶜ = actualProjectionPoleSupport f D)

include hB

/-- No selected pole lies over infinity. -/
theorem actualProjectionPoleSupport_first_union : O₂ f false ⊔ B = ⊤ := by
  apply top_unique
  intro p _
  by_cases hp : p ∈ B
  · exact Or.inr hp
  obtain ⟨a, _, ha⟩ := Set.mem_iUnion₂.mp (hB.le hp)
  rw [Scheme.Pullback.range_fst] at ha
  obtain ⟨u, hu⟩ := ha
  refine Or.inl ?_
  change f p ∈ (linePolynomialChart K false).opensRange
  rw [← hu]
  exact ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) u, rfl⟩

/-- Both actual chart denominators are units on the common complementary open. -/
theorem actualProjectionPoleDenominator_off (hf : f ≫ lineStructureMorphism K = q) :
    ∀ l, O₂ f l ⊓ B ≤ X.basicOpen (actualProjectionPoleDenominator q f D l) := by
  intro l p hp
  have h (a) (ha : a ∈ D) : p ∉ Set.range (pullback.fst f (affinePoint K a)) :=
    fun hx => (hB.ge (Set.mem_iUnion₂.mpr ⟨a, ha, hx⟩)) hp.2
  cases l
  · exact mem_product (fun a => coord₂ f false - k₂ q f false a) p hp.1 D
      fun a ha => actualProjectionPole_finiteChart_unit q f hf p hp.1 (h a ha)
  · exact mem_product (fun a => 1 - coord₂ f true * k₂ q f true a) p hp.1 D
      fun a ha => actualProjectionPole_reciprocalChart_unit q f hf p hp.1 (h a ha)

/-- Every original component has both finite and polar points for a nonempty support. -/
theorem actualProjectionPoleSupport_component_test [IsFinite f] [Flat f] (hD : D.Nonempty) :
    ∀ C ∈ irreducibleComponents X, ∃ x ∈ C, ∃ y ∈ C, x ∈ B ∧ y ∉ B := by
  intro C hC
  obtain ⟨a, ha⟩ := hD
  obtain ⟨x, hx, hxB⟩ := actualProjectionPoleSupport_complement_meets f D B hB.le C hC
  obtain ⟨y, hy, hyD⟩ := actualProjection_affineFibre_meetsComponent f a C hC
  exact ⟨x, hx, y, hy, hxB, hB.ge (Set.mem_iUnion₂.mpr ⟨a, ha, hyD⟩)⟩

end ProjectionPoleProductCharts

section ProjectionCommonPoleDivisor

/-! One reduced support for independent principal parts on the original projection. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory Module
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1

section Ring

variable {K A B S : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing S]
  [Algebra K A] [Algebra K B] [Algebra K S] (r : A →ₐ[K] S) (s : B →ₐ[K] S)
  (t : A) (u : B) (htu : r t * s u = 1)

include htu in
/-- The two product equations transform by the original overlap unit. -/
theorem actualProjectionPoleProduct_transition (D : Finset K) :
    r (∏ a ∈ D, (t - algebraMap K A a)) =
      r t ^ D.card * s (∏ a ∈ D, (1 - u * algebraMap K B a)) := by
  rw [map_prod, map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [map_sub, map_sub, map_mul, map_one, r.commutes, s.commutes,
    mul_sub, mul_one, ← mul_assoc, htu, one_mul]

include htu in
/-- Clearing the other distinct factors preserves the given overlap representative. -/
theorem actualProjectionPoleProduct_clear_simple (D : Finset K) {a : K} (ha : a ∈ D)
    (w : S) (x : A) (y : B) (hw : (r t - algebraMap K S a) * w = r x - r t * s y) :
    ∃ (x' : A) (y' : B), r (∏ b ∈ D, (t - algebraMap K A b)) * w =
      r x' - r t ^ D.card * s y' := by
  classical
  let E := D.erase a
  let x₀ := ∏ b ∈ E, (t - algebraMap K A b)
  let y₀ := ∏ b ∈ E, (1 - u * algebraMap K B b)
  have hc : D.card = E.card + 1 := (Finset.card_erase_add_one ha).symm
  have he : r x₀ = r t ^ E.card * s y₀ :=
    actualProjectionPoleProduct_transition r s t u htu E
  have hd : (∏ b ∈ D, (t - algebraMap K A b)) = x₀ * (t - algebraMap K A a) :=
    (Finset.prod_erase_mul D (fun b => t - algebraMap K A b) ha).symm
  refine ⟨x₀ * x, y₀ * y, ?_⟩
  rw [hd, map_mul, map_sub, r.commutes, mul_assoc, hw, map_mul, map_mul,
    mul_sub, he, hc, pow_succ]
  ring

end Ring

variable {K : Type} [Field K] {X : Scheme.{0}} {g : ℕ}
  (q : X ⟶ Spec (CommRingCat.of K)) (f : X ⟶ projectiveLine K)

private abbrev O₃ (K : Type) [Field K] (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev U (i : Bool) := f ⁻¹ᵁ O₃ K i
private abbrev W := U f false ⊓ U f true
private abbrev coord₃ (i : Bool) := f.app (O₃ K i) (linePositivePowerChartCoordinate K i)

private def groundRes {V Z : X.Opens} (h : Z ≤ V) :
    letI := actualOpenGroundAlgebra q V
    letI := actualOpenGroundAlgebra q Z
    Γ(X, V) →ₐ[K] Γ(X, Z) :=
  letI := actualOpenGroundAlgebra q V
  letI := actualOpenGroundAlgebra q Z
  { toRingHom := (actualPoleRestrict h).hom
    commutes' := fun a =>
      actualPoleRestrict_comp h le_top (WP.Geometry.GroundSections.constants q a) }

set_option maxHeartbeats 1250000 in
-- The actual restriction maps remember the two distinct structure algebra instances.
/-- A single nonempty finite set of good fibres works simultaneously for all
basis elements, including the empty basis in genus zero. -/
theorem exists_actualProjectionSimplePoleBasis_commonDivisor
    (P : PrestableFieldFibre q g) [IsFinite f] {G : Set K} (hG : G.Infinite) :
    letI := actualOpenGroundAlgebra q (U f false)
    letI := actualOpenGroundAlgebra q (U f true)
    letI := actualOpenGroundAlgebra q (W f)
    let r := groundRes q (show W f ≤ U f false from inf_le_left)
    let s := groundRes q (show W f ≤ U f true from inf_le_right)
    let t := coord₃ f false
    let u := coord₃ f true
    ∃ (D : Finset K) (b : Basis (Fin g) K (nativeStructureCohomology q 1))
      (w : Fin g → Γ(X, W f)), D.Nonempty ∧ (↑D : Set K) ⊆ G ∧
        r (∏ a ∈ D, (t - algebraMap K Γ(X, U f false) a)) =
          r t ^ D.card * s (∏ a ∈ D, (1 - u * algebraMap K Γ(X, U f true) a)) ∧
        ∀ i, actualProjectionOverlapNativeClass q f (w i) = b i ∧
          w i ∈ actualProjectionSimplePoleOverlaps q f (D : Set K) ∧
          ∃ (x : Γ(X, U f false)) (y : Γ(X, U f true)),
            r (∏ a ∈ D, (t - algebraMap K Γ(X, U f false) a)) * w i =
              r x - r t ^ D.card * s y := by
  classical
  let : Algebra K Γ(X, U f false) := actualOpenGroundAlgebra q (U f false)
  let : Algebra K Γ(X, U f true) := actualOpenGroundAlgebra q (U f true)
  let : Algebra K Γ(X, W f) := actualOpenGroundAlgebra q (W f)
  let r := groundRes q (show W f ≤ U f false from inf_le_left)
  let s := groundRes q (show W f ≤ U f true from inf_le_right)
  let t := coord₃ f false
  let u := coord₃ f true
  have htu : r t * s u = 1 := (actualFiniteProjection_reciprocalCoordinates f).2.2
  obtain ⟨b, hb⟩ := exists_actualProjectionSimplePoleBasis q P f hG
  choose w hw hwb using hb
  change ∀ i, ∃ a ∈ G, ∃ (x : Γ(X, U f false)) (y : Γ(X, U f true)),
    (r t - algebraMap K Γ(X, W f) a) * w i = r x - r t * s y at hw
  choose a ha x y hxy using hw
  obtain ⟨c, hc⟩ := hG.nonempty
  let D := insert c (Finset.univ.image a)
  have hi (i : Fin g) : a i ∈ D :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i))
  refine ⟨D, b, w, ⟨c, Finset.mem_insert_self _ _⟩, ?_,
    actualProjectionPoleProduct_transition r s t u htu D, fun i =>
      ⟨hwb i, ⟨a i, hi i, x i, y i, hxy i⟩,
        actualProjectionPoleProduct_clear_simple r s t u htu D (hi i) (w i) (x i) (y i)
          (hxy i)⟩⟩
  intro d hd
  rcases Finset.mem_insert.mp hd with rfl | h
  · exact hc
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  exact ha i

end ProjectionCommonPoleDivisor

section ProjectionPoleNumeratorBasis

/-! One common reduced support and actual numerator representatives of a geometric basis. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.Prestable WP.Geometry.ProjectiveLineSpecialPoints
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K] {X : Scheme.{0}} {g : ℕ}
  (q : X ⟶ Spec (CommRingCat.of K)) (f : X ⟶ projectiveLine K)

private abbrev O₄ (l : Bool) := f ⁻¹ᵁ (linePolynomialChart K l).opensRange
private abbrev W₄ := O₄ f false ⊓ O₄ f true
private abbrev t := f.app (linePolynomialChart K false).opensRange
  (linePositivePowerChartCoordinate K false)

/-- The two-chart representatives in the actual native H¹ use the same finite set of
original fibres as the two denominators. -/
def ActualProjectionPoleNumeratorBasis [IsFinite f] (D : Finset K) (g : ℕ) : Prop :=
  let d := actualProjectionPoleDenominator q f D
  ∃ (b : Basis (Fin g) K (nativeStructureCohomology q 1)) (w : Fin g → Γ(X, W₄ f))
    (u : Γ(X, W₄ f)) (x : Fin g → ∀ l, Γ(X, O₄ f l)),
    (∀ i, actualProjectionOverlapNativeClass q f (w i) = b i) ∧
    actualPoleRestrict inf_le_left (d false) = u * actualPoleRestrict inf_le_right (d true) ∧
    ∀ i, actualPoleRestrict inf_le_left (d false) * w i =
      actualPoleRestrict inf_le_left (x i false) - u * actualPoleRestrict inf_le_right (x i true)

set_option maxHeartbeats 1700000 in
-- The native ground algebras of the two actual inverse-image opens differ from each other.
private theorem numeratorBasis [IsFinite f] (P : PrestableFieldFibre q g)
    {G : Set K} (hG : G.Infinite) :
    ∃ D : Finset K, D.Nonempty ∧ (↑D : Set K) ⊆ G ∧
      ActualProjectionPoleNumeratorBasis q f D g := by
  let : Algebra K Γ(X, O₄ f false) := actualOpenGroundAlgebra q (O₄ f false)
  let : Algebra K Γ(X, O₄ f true) := actualOpenGroundAlgebra q (O₄ f true)
  let : Algebra K Γ(X, W₄ f) := actualOpenGroundAlgebra q (W₄ f)
  obtain ⟨D, b, w, hD, hgood, ht, hw⟩ :=
    exists_actualProjectionSimplePoleBasis_commonDivisor q f P hG
  choose x₀ x₁ hx using fun i => (hw i).2.2
  let x (i : Fin g) : ∀ l, Γ(X, O₄ f l)
    | false => x₀ i
    | true => x₁ i
  exact ⟨D, hD, hgood, b, w, (actualPoleRestrict inf_le_left (t f)) ^ D.card, x,
    fun i => (hw i).1, ht, hx⟩

/-- The same finite projection gives the reduced smooth support, avoidance of arbitrary
finitely many forbidden points, and independent principal parts at these very points. -/
theorem exists_actualProjectionPoleNumeratorBasis
    [IsAlgClosed K] [CharZero K] [IsReduced X] [LocallyOfFinitePresentation q]
    (P : PrestableFieldFibre q g) (T : Set X) (hT : T.Finite) :
    ∃ (f : X ⟶ projectiveLine K) (hf : IsFinite f) (D : Finset K),
      letI := hf
      f ≫ lineStructureMorphism K = q ∧ Flat f ∧ D.Nonempty ∧
      (∀ a ∈ D, IsReduced (pullback f (affinePoint K a))) ∧
      actualProjectionPoleSupport f D ⊆ (q.smoothLocus : Set X) \ T ∧
      ActualProjectionPoleNumeratorBasis q f D g := by
  obtain ⟨f, hf, hfin, hflat, _, _, bad, hb, hg⟩ :=
    exists_actualNodalCurve_finiteFlatProjection_reduced_affineFibres q P T hT
  let : IsFinite f := hfin
  obtain ⟨D, hD, hgood, hnum⟩ := numeratorBasis q f P (Set.infinite_univ.sdiff hb)
  refine ⟨f, hfin, D, hf, hflat, hD, fun a ha => (hg a (hgood ha).2).1, ?_, hnum⟩
  intro z hz
  obtain ⟨a, ha, ha'⟩ := Set.mem_iUnion₂.mp hz
  exact (hg a (hgood ha).2).2.2 ha'

end ProjectionPoleNumeratorBasis

end WP.AlgebraicGeometry.MarkedCurves
