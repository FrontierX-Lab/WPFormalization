import Papers.WP.Proof.AlgebraicGeometry.ActualNodalReducedProjectionFibres
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSchemeRationalPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectionSimplePoleOverlap
import Mathlib.RingTheory.Polynomial.Ideal
import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleCech
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange

/-! Every original component meets every good fibre of the finite flat projection. -/

noncomputable section

namespace WP.AlgebraicGeometry.MarkedCurves

section ProjectionPoleSupport

set_option autoImplicit false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.Prestable WP.Geometry.ProjectiveLineSpecialPoints

variable {X Y : Scheme.{0}}

/-- Lift a generalization of the image of the component's generic point. Its lift
must belong to that very component, and properness then gives all target points. -/
theorem actualProperFlat_component_image [IrreducibleSpace Y] (f : X ⟶ Y)
    [IsProper f] [Flat f] (C : Set X) (hC : C ∈ irreducibleComponents X) :
    f '' C = Set.univ := by
  have hclosed := isClosed_of_mem_irreducibleComponents C hC
  obtain ⟨x, hx⟩ := QuasiSober.sober hC.1 hclosed
  obtain ⟨u, hu, hfu⟩ := Flat.generalizingMap f (genericPoint_specializes (f x))
  have hs : C ⊆ closure {u} :=
    (hx.mem_closed_set_iff isClosed_closure).mp (specializes_iff_mem_closure.mp hu)
  have huC : u ∈ C := hC.2 isIrreducible_singleton.closure hs (subset_closure rfl)
  have hmem : genericPoint Y ∈ f '' C := ⟨u, huC, hfu⟩
  exact Set.eq_univ_of_univ_subset
    (((genericPoint_spec Y).mem_closed_set_iff (f.isClosedMap C hclosed)).mp hmem)

variable {K : Type} [Field K]

/-- Each scheme-theoretic fibre over the specified affine coordinate has a point
on every irreducible component of the original source. -/
theorem actualProjection_affineFibre_meetsComponent (f : X ⟶ projectiveLine K)
    [IsFinite f] [Flat f] (a : K) (C : Set X) (hC : C ∈ irreducibleComponents X) :
    (C ∩ Set.range (pullback.fst f (affinePoint K a))).Nonempty := by
  let : IrreducibleSpace (projectiveLine K) :=
    WP.Geometry.ProjectiveLineGeometry.projectiveLine_irreducible K
  let y := IsLocalRing.closedPoint K
  have ht : affinePoint K a y ∈ f '' C := by
    rw [actualProperFlat_component_image f C hC]
    exact Set.mem_univ _
  obtain ⟨x, hx, hxy⟩ := ht
  rw [Scheme.Pullback.range_fst]
  exact ⟨x, hx, y, hxy.symm⟩

/-- In particular no extra component-specific sections are needed on the
geometric fibre, even when the first cohomology has dimension zero. -/
theorem exists_actualNodalCurve_reducedFibre_meeting_all_components
    [CharZero K] [IsAlgClosed K] [IsReduced X] {g : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation q]
    (P : PrestableFieldFibre q g) (T : Set X) (hT : T.Finite) :
    ∃ (f : X ⟶ projectiveLine K) (a : K),
      f ≫ lineStructureMorphism K = q ∧ IsFinite f ∧ Flat f ∧
      IsReduced (pullback f (affinePoint K a)) ∧
      Set.range (pullback.fst f (affinePoint K a)) ⊆ (q.smoothLocus : Set X) \ T ∧
      ∀ C ∈ irreducibleComponents X,
        (C ∩ Set.range (pullback.fst f (affinePoint K a))).Nonempty := by
  obtain ⟨f, hq, hfin, hflat, _, _, bad, hb, good⟩ :=
    exists_actualNodalCurve_finiteFlatProjection_reduced_affineFibres q P T hT
  obtain ⟨a, ha⟩ := hb.exists_notMem
  let : IsFinite f := hfin
  let : Flat f := hflat
  exact ⟨f, a, hq, hfin, hflat, (good a ha).1, (good a ha).2.2,
    actualProjection_affineFibre_meetsComponent f a⟩

end ProjectionPoleSupport

section ProjectionPoleRationalPoints

/-! Label all points in the selected good fibres of the original finite projection. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
  (f : X ⟶ projectiveLine K) [IsFinite f]

private theorem polePoint_over (a : K) : affinePoint K a ≫ lineStructureMorphism K = 𝟙 _ := by
  change (Spec.map (CommRingCat.ofHom (aeval a).toRingHom) ≫ linePolynomialChart K false) ≫
    lineStructureMorphism K = _
  rw [Category.assoc, linePolynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact Polynomial.aeval_C _ r

/-- The finite union uses the actual scheme-theoretic fibres of the projection. -/
def actualProjectionPoleSupport (D : Finset K) : Set X :=
  ⋃ a ∈ (D : Set K), Set.range (pullback.fst f (affinePoint K a))

private theorem finite_pullback_over_affinePoint (a : K) :
    Finite ↥(pullback f (affinePoint K a)) := by
  let p := pullback.snd f (affinePoint K a)
  have h := p.finite_preimage (Set.finite_univ (α := ↥(Spec (CommRingCat.of K))))
  exact Set.finite_univ_iff.mp (by simpa only [Set.preimage_univ] using h)

theorem actualProjectionPoleSupport_finite (D : Finset K) :
    (actualProjectionPoleSupport f D).Finite := by
  refine D.finite_toSet.biUnion fun a _ => ?_
  let : Finite ↥(pullback f (affinePoint K a)) := finite_pullback_over_affinePoint f a
  exact Set.finite_range _

/-- Every component meets the fibre at infinity, disjoint from all selected affine fibres. -/
theorem actualProjectionPoleSupport_complement_meets [Flat f]
    (D : Finset K) (B : X.Opens) (hB : (B : Set X)ᶜ ⊆ actualProjectionPoleSupport f D) :
    ∀ C ∈ irreducibleComponents X, ∃ z ∈ C, z ∈ B := by
  let : IrreducibleSpace (projectiveLine K) :=
    WP.Geometry.ProjectiveLineGeometry.projectiveLine_irreducible K
  intro C hC
  let k := IsLocalRing.closedPoint K
  have hInfinity : infinityPoint K k ∈ f '' C := by
    rw [actualProperFlat_component_image f C hC]
    exact Set.mem_univ _
  obtain ⟨z, hz, he⟩ := hInfinity
  have hzB : z ∈ B := by
    by_contra h
    obtain ⟨a, _, ha⟩ := Set.mem_iUnion₂.mp (hB h)
    rw [Scheme.Pullback.range_fst] at ha
    obtain ⟨u, hu⟩ := ha
    have h₁ : affinePoint K a u ∈ lineZChart K := by
      change u ∈ affinePoint K a ⁻¹ᵁ lineZChart K
      rw [affinePoint_preimage_z]
      trivial
    have h₂ : infinityPoint K k ∉ lineZChart K := by
      change k ∉ infinityPoint K ⁻¹ᵁ lineZChart K
      rw [infinityPoint_preimage_z]
      simp
    rw [hu, he] at h₁
    exact h₂ h₁
  exact ⟨z, hz, hzB⟩

/-- The common complement is dense on the original curve. -/
theorem actualProjectionPoleSupport_complement_dense [Flat f]
    (D : Finset K) (B : X.Opens) (hB : (B : Set X)ᶜ ⊆ actualProjectionPoleSupport f D) :
    Dense (B : Set X) := by
  intro y
  let C := irreducibleComponent y
  have hC : C ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents _
  obtain ⟨x, hx⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  obtain ⟨z, hz, hzB⟩ := actualProjectionPoleSupport_complement_meets f D B hB C hC
  have hxB : x ∈ B := (hx.specializes hz).mem_open B.isOpen hzB
  exact (hx.mem_closed_set_iff isClosed_closure).mp (subset_closure hxB)
    mem_irreducibleComponent

/-- The labels run over the support itself, avoiding duplicate labels even
if several principal parts have poles on exactly the same fibre. -/
theorem exists_actualProjectionPoleSupport_sections [IsAlgClosed K] [Flat f]
    (hf : f ≫ lineStructureMorphism K = q) (D : Finset K) (hD : D.Nonempty) :
    ∃ (m : ℕ) (p : Fin m → (Spec (CommRingCat.of K) ⟶ X)),
      (∀ i, p i ≫ q = 𝟙 _) ∧
      Function.Injective (fun i => p i (IsLocalRing.closedPoint K)) ∧
      Set.range (fun i => p i (IsLocalRing.closedPoint K)) = actualProjectionPoleSupport f D ∧
      ∀ C ∈ irreducibleComponents X, ∃ i, p i (IsLocalRing.closedPoint K) ∈ C := by
  classical
  let Z := actualProjectionPoleSupport f D
  let : Fintype Z := (actualProjectionPoleSupport_finite f D).fintype
  let e := (Fintype.equivFin Z).symm
  have ex (x : Z) : ∃ p : Spec (CommRingCat.of K) ⟶ X,
      p ≫ q = 𝟙 _ ∧ p (IsLocalRing.closedPoint K) = x.val := by
    obtain ⟨a, _, z, hz⟩ := Set.mem_iUnion₂.mp x.property
    let : Finite ↥(pullback f (affinePoint K a)) := finite_pullback_over_affinePoint f a
    let r := pullback.snd f (affinePoint K a)
    let i := pullback.fst f (affinePoint K a)
    let s := finiteReducedScheme_rationalPoint r z
    have h : i ≫ q = r := by
      rw [← hf, ← Category.assoc, show i ≫ f = r ≫ affinePoint K a from pullback.condition,
        Category.assoc, polePoint_over, Category.comp_id]
    refine ⟨s ≫ i, ?_, ?_⟩
    · rw [Category.assoc, h]
      exact finiteReducedScheme_rationalPoint_ground r z
    · rw [Scheme.Hom.comp_apply, show s (IsLocalRing.closedPoint K) = z from
        finiteReducedScheme_rationalPoint_apply r z _]
      exact hz
  choose p hground hpoint using ex
  have hr : Set.range (fun i => p (e i) (IsLocalRing.closedPoint K)) = Z := by
    ext x
    constructor
    · rintro ⟨i, hi⟩
      have h : (e i).val = x := (hpoint (e i)).symm.trans hi
      exact h ▸ (e i).property
    · intro hx
      let z : Z := ⟨x, hx⟩
      exact ⟨e.symm z, (hpoint (e (e.symm z))).trans (congrArg Subtype.val (e.apply_symm_apply z))⟩
  refine ⟨_, fun i => p (e i), fun i => hground _, ?_, hr, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext
      ((hpoint (e i)).symm.trans (hij.trans (hpoint (e j)))))
  · intro C hC
    obtain ⟨a, ha⟩ := hD
    obtain ⟨x, hx, hax⟩ := actualProjection_affineFibre_meetsComponent f a C hC
    have hZ : x ∈ Z := Set.mem_iUnion₂.mpr ⟨a, ha, hax⟩
    have hin : x ∈ Set.range (fun i => p (e i) (IsLocalRing.closedPoint K)) := by
      rw [hr]
      exact hZ
    obtain ⟨i, hi⟩ := hin
    exact ⟨i, (congrArg (fun z => z ∈ C) hi).mpr hx⟩

end ProjectionPoleRationalPoints

section ProjectionPoleDenominatorOpen

/-! The two literal denominator sections are units away from the indicated fibres. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.GroundSections
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K] {X : Scheme.{0}}

private abbrev O (K : Type) [Field K] (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev π (K : Type) [Field K] := lineStructureMorphism K
private abbrev coeff (a : K) :=
  linePositivePowerChartCoordinate K false - affineGroundConstants (π K) (O K false) a

set_option maxHeartbeats 1600000 in
-- Resolve the scalar comparison independently of the subtraction of the chart coordinate.
private theorem firstChart_ground (a : K) :
    (affineImageSectionsIso (linePolynomialChart K false)).hom
      (affineGroundConstants (π K) (O K false) a) = Polynomial.C a := by
  let j := linePolynomialChart K false
  let E := affineImageSectionsIso j
  have ht : (j ≫ π K).appLE ⊤ ⊤ (by simp) = (j ≫ π K).appTop := by
    change (j ≫ π K).appTop ≫
      (Spec (CommRingCat.of (Polynomial K))).presheaf.map (𝟙 (op ⊤)) = _
    rw [(Spec (CommRingCat.of (Polynomial K))).presheaf.map_id (op ⊤), Category.comp_id]
  have he : affineGroundConstants (π K) (O K false) ≫ E.hom =
      CommRingCat.ofHom (C : K →+* Polynomial K) := by
    dsimp only [E, affineImageSectionsIso, Iso.trans_hom, Iso.symm_hom]
    rw [imageSections_inv, affineGroundConstants, Category.assoc,
      ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom, Scheme.Hom.appLE_comp_appLE,
      ht, linePolynomialChart_ground K false, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
    rfl
  have ha := ConcreteCategory.congr_hom he a
  change E.hom (affineGroundConstants (π K) (O K false) a) = Polynomial.C a at ha
  exact ha

set_option maxHeartbeats 1450000 in
-- Align the affine scheme section and polynomial subtraction through the original ring equivalence.
theorem actualProjectionPole_chart_shifted (a : K) :
    (affineImageSectionsIso (linePolynomialChart K false)).hom (coeff a) = Polynomial.X - C a := by
  let e := (affineImageSectionsIso (linePolynomialChart K false)).commRingCatIsoToRingEquiv
  change e (e.symm Polynomial.X - affineGroundConstants (π K) (O K false) a) = _
  rw [map_sub, RingEquiv.apply_symm_apply]
  exact congrArg (fun p : Polynomial K => Polynomial.X - p) (firstChart_ground a)

private theorem on_first_chart (a : K) (v : projectiveLine K)
    (hv : v ∈ O K false) (h : v ∉ Set.range (affinePoint K a)) :
    v ∈ (projectiveLine K).basicOpen (coeff a) := by
  let j := linePolynomialChart K false
  let P := CommRingCat.of (Polynomial K)
  let e := Spec.map (CommRingCat.ofHom (evalRingHom a))
  have he : affinePoint K a = e ≫ j := rfl
  obtain ⟨z, rfl⟩ := (show v ∈ Set.range j from hv)
  have hz : z ∉ Set.range e := by
    rintro ⟨w, rfl⟩
    exact h ⟨w, by rw [he]; rfl⟩
  have hr : Set.range e =
      PrimeSpectrum.zeroLocus ({Polynomial.X - C a} : Set (Polynomial K)) := by
    change Set.range (PrimeSpectrum.comap (evalRingHom a)) = _
    rw [range_comap_of_surjective K (evalRingHom a) (fun b => ⟨C b, eval_C⟩),
      Polynomial.ker_evalRingHom, PrimeSpectrum.zeroLocus_span]
  have htop : j ⁻¹ᵁ j.opensRange = ⊤ := j.preimage_opensRange
  have hpre : j ⁻¹ᵁ (projectiveLine K).basicOpen (coeff a) =
      PrimeSpectrum.basicOpen (Polynomial.X - C a) := by
    have hcoeff : (Scheme.ΓSpecIso P).hom
        (j.appLE j.opensRange ⊤ htop.ge (coeff a)) = Polynomial.X - C a := by
      rw [← imageSections_inv j]
      exact actualProjectionPole_chart_shifted a
    rw [Scheme.preimage_basicOpen]
    have hV := (Spec P).basicOpen_res (j.app j.opensRange (coeff a)) (homOfLE htop.ge).op
    change (Spec P).basicOpen (j.appLE j.opensRange ⊤ htop.ge (coeff a)) =
      ⊤ ⊓ (Spec P).basicOpen (j.app j.opensRange (coeff a)) at hV
    rw [top_inf_eq] at hV
    rw [← hV, basicOpen_eq_of_affine', hcoeff]
  change z ∈ j ⁻¹ᵁ (projectiveLine K).basicOpen (coeff a)
  rw [hpre, PrimeSpectrum.mem_basicOpen]
  rw [hr] at hz
  exact fun hx => hz (Set.singleton_subset_iff.mpr hx)

variable (q : X ⟶ Spec (CommRingCat.of K)) (f : X ⟶ projectiveLine K)
  (hf : f ≫ lineStructureMorphism K = q)

private abbrev U (b : Bool) := f ⁻¹ᵁ O K b
private abbrev u (b : Bool) := f.app (O K b) (linePositivePowerChartCoordinate K b)

private abbrev k (V : X.Opens) (a : K) : Γ(X, V) :=
  actualPoleRestrict le_top (constants q a)

include hf in
theorem actualProjectionPole_pull_coordinate (a : K) :
    f.app (O K false) (coeff a) = u f false - k q (U f false) a := by
  have h0 : affineGroundConstants q ⊤ = constants q := congrArg
    (fun r => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ r) q.appLE_eq_app
  have hl := affineGroundConstants_restrict q (show U f false ≤ ⊤ from le_top)
  rw [h0] at hl
  have hp : affineGroundConstants (π K) (O K false) ≫ f.app (O K false) =
      affineGroundConstants q (U f false) := by
    rw [← hf, affineGroundConstants, Category.assoc, f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    rfl
  have h := ConcreteCategory.congr_hom (hp.trans hl.symm) a
  unfold coeff
  rw [map_sub]
  exact congrArg (u f false - ·) h

include hf in
/-- A point not lying in the original fibre over a sees a unit on the first chart. -/
theorem actualProjectionPole_finiteChart_unit {a : K} (p : X) (hp : p ∈ U f false)
    (ha : p ∉ Set.range (pullback.fst f (affinePoint K a))) :
    p ∈ X.basicOpen (u f false - k q (U f false) a) := by
  rw [Scheme.Pullback.range_fst] at ha
  rw [← actualProjectionPole_pull_coordinate q f hf a, ← Scheme.preimage_basicOpen]
  exact on_first_chart a (f p) hp ha

include hf in
/-- The reciprocal denominator also has no zeros away from the same fibre,
including at the point at infinity. -/
theorem actualProjectionPole_reciprocalChart_unit {a : K} (p : X) (hp : p ∈ U f true)
    (ha : p ∉ Set.range (pullback.fst f (affinePoint K a))) :
    p ∈ X.basicOpen (1 - u f true * k q (U f true) a) := by
  let z := u f true * k q (U f true) a
  have hsum := X.basicOpen_add_le (1 - z) z
  rw [sub_add_cancel, X.basicOpen_one, show z = u f true * k q (U f true) a from rfl,
    X.basicOpen_mul] at hsum
  rcases (hsum hp) with h | h
  · exact h
  have hu : X.basicOpen (u f true) = U f false ⊓ U f true := by
    change X.basicOpen (f.app (O K true) (linePositivePowerChartCoordinate K true)) = _
    have he : (projectiveLine K).basicOpen (linePositivePowerChartCoordinate K true) =
        (lineOverlap K).opensRange := by
      simpa only [pow_one] using linePositivePowerChartCoordinate_basicOpen K true Nat.zero_lt_one
    rw [← Scheme.preimage_basicOpen, he, lineOverlap_range, Scheme.Hom.preimage_inf]
  have hw : p ∈ U f false ⊓ U f true := hu ▸ h.1
  let W := U f false ⊓ U f true
  let r := actualPoleRestrict (show W ≤ U f false from inf_le_left)
  let s := actualPoleRestrict (show W ≤ U f true from inf_le_right)
  have hx := actualProjectionPole_finiteChart_unit q f hf p hw.1 ha
  have ht : r (u f false) * s (u f true) = 1 :=
    (actualFiniteProjection_reciprocalCoordinates f).2.2
  have hc : r (k q (U f false) a) = s (k q (U f true) a) :=
    (actualPoleRestrict_comp inf_le_left le_top (constants q a)).trans
      (actualPoleRestrict_comp inf_le_right le_top (constants q a)).symm
  have he : r (u f false - k q (U f false) a) =
      r (u f false) * s (1 - u f true * k q (U f true) a) := by
    rw [map_sub, map_sub, map_one, map_mul, mul_sub, mul_one, ← mul_assoc, ht, one_mul, hc]
  have hz : p ∈ X.basicOpen (r (u f false - k q (U f false) a)) := by
    rw [show X.basicOpen (r _) = _ from X.basicOpen_res _ _]
    exact ⟨hw, hx⟩
  rw [he, X.basicOpen_mul, show X.basicOpen (s _) = _ from X.basicOpen_res _ _] at hz
  exact hz.2.2

end ProjectionPoleDenominatorOpen

section ProjectionPoleFirstResidue

/-! A simple pole numerator on the first projection chart determines one scalar residue. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory Opposite
open WP.AlgebraicGeometry.CurveGenus

private theorem cancelEquation {R : Type} [CommRing R] {t d v x c u z : R}
    (ht : IsUnit t) (hd : t = d * v) (hy : v * x - c = t * u) (hz : t * z = c) :
    x = d * (z + u) := by
  apply ht.mul_right_inj.mp
  calc
    t * x = d * (v * x) := by rw [hd, mul_assoc]
    _ = d * (t * z + t * u) := by rw [hz, ← hy, add_comm c, sub_add_cancel]
    _ = t * (d * (z + u)) := by rw [← mul_add, mul_left_comm]

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
  {V A B : X.Opens}

set_option maxHeartbeats 1050000 in
-- Three restriction maps are compared on the same actual punctured intersection.
/-- Suppose the numerator has denominator d and the mark has local equation t.
The quotient by t need only be generated by constants, allowing also the empty cut.
The resulting coefficient works for every expression with that prescribed residue. -/
theorem exists_actualProjectionPole_first_residue (t : Γ(X, V)) (d x : Γ(X, A))
    (ht : X.basicOpen t = V ⊓ B)
    (hd : actualPoleRestrict (show V ⊓ A ≤ A from inf_le_right) d ∣
      actualPoleRestrict inf_le_left t)
    (hk : ∀ y : Γ(X, V ⊓ A), ∃ c : K,
      actualPoleRestrict inf_le_left t ∣ y - affineGroundConstants q (V ⊓ A) c) :
    ∃ c : K, ∀ z : Γ(X, V ⊓ B),
      actualPoleRestrict inf_le_left t * z =
        actualPoleRestrict inf_le_left (affineGroundConstants q V c) →
      ∃ u : Γ(X, V ⊓ A),
        actualPoleRestrict (show V ⊓ A ⊓ B ≤ A from inf_le_left.trans inf_le_right) x =
          actualPoleRestrict (inf_le_left.trans inf_le_right) d *
            (actualPoleRestrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right) z +
              actualPoleRestrict inf_le_left u) := by
  let W := V ⊓ A ⊓ B
  have i : W ≤ V ⊓ A := inf_le_left
  have j : W ≤ V ⊓ B := inf_le_inf_right _ inf_le_left
  have k : W ≤ V := j.trans inf_le_left
  have hunit : IsUnit (actualPoleRestrict k t) := by
    have l : W ≤ X.basicOpen t := j.trans ht.ge
    rw [← actualPoleRestrict_comp l (X.basicOpen_le t)]
    exact (X.toRingedSpace.isUnit_res_basicOpen t).map (actualPoleRestrict l).hom
  obtain ⟨v, hv⟩ := hd
  obtain ⟨c, u, hu⟩ := hk (v * actualPoleRestrict inf_le_right x)
  refine ⟨c, fun z hz => ⟨u, ?_⟩⟩
  have h₁ := congrArg (actualPoleRestrict i) hv
  have h₂ := congrArg (actualPoleRestrict i) hu
  have h₃ := congrArg (actualPoleRestrict j) hz
  have hc {D E : X.Opens} (l : D ≤ E) :
      actualPoleRestrict l (affineGroundConstants q E c) = affineGroundConstants q D c :=
    ConcreteCategory.congr_hom (affineGroundConstants_restrict q l) c
  simp only [map_mul, map_sub, actualPoleRestrict_comp, hc] at h₁ h₂ h₃
  exact cancelEquation hunit h₁ h₂ h₃

end ProjectionPoleFirstResidue

section ProjectionPoleResiduePatch

/-! Transfer of a local residue to the reciprocal chart of an actual two-open presentation. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

variable {X : Scheme.{0}}

private theorem patch {V A B : X.Opens} (h : A ⊔ B = ⊤)
    (u : Γ(X, V ⊓ A)) (v : Γ(X, V ⊓ B))
    (he : ∀ (W : X.Opens) (i : W ≤ V ⊓ A) (j : W ≤ V ⊓ B),
      actualPoleRestrict i u = actualPoleRestrict j v) :
    ∃ z : Γ(X, V), actualPoleRestrict inf_le_left z = v := by
  let O : Bool → X.Opens
    | false => V ⊓ A
    | true => V ⊓ B
  let x : ∀ i, Γ(X, O i)
    | false => u
    | true => v
  have hO (i : Bool) : O i ≤ V := by cases i <;> exact inf_le_left
  have hc : iSup O = V := by
    rw [iSup_bool_eq]
    change V ⊓ B ⊔ V ⊓ A = V
    rw [sup_comm, ← inf_sup_left, h, inf_top_eq]
  have heq : TopCat.Presheaf.IsCompatible X.presheaf O x := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact he _ inf_le_left inf_le_right
    · exact (he _ inf_le_right inf_le_left).symm
    · rfl
  obtain ⟨z, hz, _⟩ := X.sheaf.existsUnique_gluing' O V (fun i => homOfLE (hO i)) hc.ge x heq
  exact ⟨z, hz true⟩

private theorem patchUnits {A B : X.Opens} {d : Γ(X, A)} (i : B ≤ A)
    (hd : B ≤ X.basicOpen d) : IsUnit (actualPoleRestrict i d) := by
  rw [← actualPoleRestrict_comp hd (X.basicOpen_le d)]
  exact (X.toRingedSpace.isUnit_res_basicOpen d).map (actualPoleRestrict hd).hom

private theorem compareQuotients {R : Type} [CommRing R] {a b x y w z u v : R}
    (ha : IsUnit a) (hb : IsUnit b) (hw : a * b * w = b * x - a * y)
    (hx : x = a * (z + u)) (hy : y = b * (z + v)) : u - w = v := by
  apply (ha.mul hb).mul_right_inj.mp
  rw [mul_sub, hw, hx, hy]
  ring

set_option maxHeartbeats 1400000 in
-- Compare the common restrictions on an arbitrary subopen before applying sheaf gluing.
/-- When all poles lie on the first chart, it suffices to specify the residue there.
The correction on the second chart is obtained by gluing the overlap correction to
the regular difference on the complement of the poles. -/
theorem actualProjectionPole_transfer_residue {A C B V : X.Opens} (hc : A ⊔ B = ⊤)
    (a x : Γ(X, A)) (b y : Γ(X, C)) (w : Γ(X, A ⊓ C)) (z : Γ(X, V ⊓ B))
    (ha : A ⊓ B ≤ X.basicOpen a) (hb : C ⊓ B ≤ X.basicOpen b)
    (hw : actualPoleRestrict inf_le_left a * actualPoleRestrict inf_le_right b * w =
      actualPoleRestrict inf_le_right b * actualPoleRestrict inf_le_left x -
        actualPoleRestrict inf_le_left a * actualPoleRestrict inf_le_right y)
    (u : Γ(X, V ⊓ A))
    (hx : actualPoleRestrict (show V ⊓ A ⊓ B ≤ A from inf_le_left.trans inf_le_right) x =
      actualPoleRestrict (inf_le_left.trans inf_le_right) a *
        (actualPoleRestrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right) z +
          actualPoleRestrict inf_le_left u)) :
    ∃ v : Γ(X, V ⊓ C),
      actualPoleRestrict (show V ⊓ C ⊓ B ≤ C from inf_le_left.trans inf_le_right) y =
        actualPoleRestrict (inf_le_left.trans inf_le_right) b *
          (actualPoleRestrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right) z +
            actualPoleRestrict inf_le_left v) := by
  let Q := V ⊓ C
  have hC : Q ⊓ B ≤ C := inf_le_left.trans inf_le_right
  have hVB : Q ⊓ B ≤ V ⊓ B := inf_le_inf_right _ inf_le_left
  have hunit := patchUnits hC ((le_inf hC inf_le_right).trans hb)
  obtain ⟨v, hv⟩ := hunit.dvd (a := actualPoleRestrict hC y)
  let v' := v - actualPoleRestrict hVB z
  have hy : actualPoleRestrict hC y =
      actualPoleRestrict hC b * (actualPoleRestrict hVB z + v') := by
    dsimp only [v']
    rw [add_comm, sub_add_cancel, hv]
  have i : Q ⊓ A ≤ V ⊓ A := inf_le_inf_right _ inf_le_left
  have j : Q ⊓ A ≤ A ⊓ C := le_inf inf_le_right (inf_le_left.trans inf_le_right)
  let u' := actualPoleRestrict i u - actualPoleRestrict j w
  obtain ⟨t, ht⟩ := patch hc u' v' (by
    intro W k l
    have hA := k.trans inf_le_right
    have hB := l.trans inf_le_right
    have hD := l.trans hC
    have h₀ := congrArg (actualPoleRestrict (le_inf (k.trans i) hB)) hx
    have h₁ := congrArg (actualPoleRestrict l) hy
    have h₂ := congrArg (actualPoleRestrict (k.trans j)) hw
    simp only [map_mul, map_add, actualPoleRestrict_comp] at h₀ h₁
    simp only [map_mul, map_sub, actualPoleRestrict_comp] at h₂
    dsimp only [u']
    rw [map_sub, actualPoleRestrict_comp, actualPoleRestrict_comp]
    exact compareQuotients (patchUnits hA ((le_inf hA hB).trans ha))
      (patchUnits hD ((le_inf hD hB).trans hb)) h₂ h₀ h₁)
  refine ⟨t, ?_⟩
  rw [ht]
  exact hy

end ProjectionPoleResiduePatch

end WP.AlgebraicGeometry.MarkedCurves
