import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveOfFlatGeometricFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreRestrictIso
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectionBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFiniteMapFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFibreOriginalRelativeLineMap

/-! Flatness of finite pencils and compatibility of both opens with scalar change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry

section Squares

variable {X Y S T U V U' V' : Scheme.{0}}
    (f : X ⟶ Y) (p : Y ⟶ S) (c : T ⟶ S)

private theorem openOverSquare (a : U ⟶ X) [IsOpenImmersion a]
    (b : U' ⟶ U) (e : U' ⟶ T) {q : X ⟶ S}
    (h : IsPullback b e (a ≫ q) c) :
    ∃ j : U' ⟶ pullback q c, IsOpenImmersion j ∧
      j ≫ pullback.fst q c = b ≫ a ∧ j ≫ pullback.snd q c = e := by
  let j := pullback.lift (f := q) (g := c) (b ≫ a) e (by rw [Category.assoc]; exact h.w)
  have h₁ : j ≫ pullback.fst q c = b ≫ a := pullback.lift_fst _ _ _
  have h₂ : j ≫ pullback.snd q c = e := pullback.lift_snd _ _ _
  have h₃ : IsPullback (j ≫ pullback.snd q c) b c (a ≫ q) := by rw [h₂]; exact h.flip
  have h₄ : IsPullback j b (pullback.fst q c) a :=
    h₃.of_right h₁ (IsPullback.of_hasPullback q c).flip
  exact ⟨j, MorphismProperty.of_isPullback (P := @IsOpenImmersion) h₄.flip inferInstance,
    h₁, h₂⟩

private theorem flatOverSquares (hc : Flat (actualBaseChangedRelativeMap f p c))
    (a : U ⟶ Y) [IsOpenImmersion a] (x : V ⟶ X) [IsOpenImmersion x]
    (j : V ⟶ U) (w : x ≫ f = j ≫ a)
    {b : U' ⟶ U} {e : U' ⟶ T} (H : IsPullback b e (a ≫ p) c)
    {k : V' ⟶ V} {g : V' ⟶ U'} (D : IsPullback k g j b) : Flat g := by
  have T' : IsPullback k (g ≫ e) (x ≫ f ≫ p) c := by
    rw [← Category.assoc, w, Category.assoc]
    exact D.paste_vert H
  obtain ⟨u, hu, hu₁, hu₂⟩ := openOverSquare c a b e H
  obtain ⟨v, hv, hv₁, hv₂⟩ := openOverSquare c x k (g ≫ e) T'
  have h : g ≫ u = v ≫ actualBaseChangedRelativeMap f p c := by
    apply pullback.hom_ext
    · rw [Category.assoc, hu₁, Category.assoc, actualBaseChangedRelativeMap_fst,
        ← Category.assoc v, hv₁, Category.assoc, w, ← Category.assoc k, D.w, Category.assoc]
    · rw [Category.assoc, hu₂, Category.assoc, actualBaseChangedRelativeMap_snd, hv₂]
  exact MorphismProperty.of_postcomp @Flat
    (W' := MorphismProperty.monomorphisms _) g u (show Mono u by infer_instance)
    (by rw [h]; infer_instance)

end Squares

private abbrev test (R : Type) [CommRing R] := Spec (CommRingCat.of R)

section Algebra

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B]
    {X Y : Scheme.{0}} (f : X ⟶ Y) (p : Y ⟶ test R)
    (a : test A ⟶ Y) [IsOpenImmersion a] (x : test B ⟶ X) [IsOpenImmersion x]

private theorem algebraTest (K : Type) [Field K] [Algebra R K]
    (hK : Flat (actualBaseChangedRelativeMap f p (Spec.algebraMap R K)))
    (ha : a ≫ p = Spec.algebraMap R A) (hx : x ≫ f = Spec.algebraMap A B ≫ a) :
    Module.Flat (A ⊗[R] K) ((A ⊗[R] K) ⊗[A] B) := by
  let L := A ⊗[R] K
  let k : test L ⟶ test K := Spec.map
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : K →+* L))
  let i : test (L ⊗[A] B) ⟶ test B := Spec.map
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : B →+* L ⊗[A] B))
  have H : IsPullback (Spec.algebraMap A L) k (a ≫ p) (Spec.algebraMap R K) := by
    rw [ha]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R A K)
  have D : IsPullback i (Spec.algebraMap L (L ⊗[A] B)) (Spec.algebraMap A B)
      (Spec.algebraMap A L) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A L B)).flip
  have h := flatOverSquares f p _ hK a x _ hx H D
  exact RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp h)

set_option maxHeartbeats 1200000 in
-- Read all ring maps through the chosen chart and the same ring homomorphisms.
private theorem flatChart [Flat (f ≫ p)] [LocallyOfFinitePresentation (f ≫ p)]
    [LocallyOfFiniteType p]
    (ha : a ≫ p = Spec.algebraMap R A) (hx : x ≫ f = Spec.algebraMap A B ≫ a)
    (hfin : IsFinite (Spec.algebraMap A B))
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra R K],
      Flat (actualBaseChangedRelativeMap f p (Spec.algebraMap R K))) :
    Flat (Spec.algebraMap A B) := by
  let t := algebraMap R A
  let u := algebraMap A B
  let : Algebra R B := (u.comp t).toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have eq : Spec.map (CommRingCat.ofHom (u.comp t)) = x ≫ f ≫ p := by
    change Spec.map (CommRingCat.ofHom t ≫ CommRingCat.ofHom u) = _
    rw [← Category.assoc x, hx, Category.assoc, ha]
    exact Spec.map_comp _ _
  have ft : t.FiniteType := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom t)).mp
    change LocallyOfFiniteType (Spec.algebraMap R A)
    rw [← ha]
    infer_instance
  have fp : (u.comp t).FinitePresentation :=
    (LocallyOfFinitePresentation.SpecMap_iff (CommRingCat.ofHom (u.comp t))).mp
      (by rw [eq]; infer_instance)
  let : Module.Flat R B := (Flat.SpecMap_iff.mp
    (show Flat (Spec.map (CommRingCat.ofHom (u.comp t))) by rw [eq]; infer_instance) :
      (u.comp t).Flat)
  let : Module.Finite A B := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff (CommRingCat.ofHom u)).mp hfin)
  let : Algebra.FinitePresentation A B := RingHom.finitePresentation_algebraMap.mp
    (RingHom.FinitePresentation.of_comp_finiteType t fp ft)
  let : Module.FinitePresentation A B :=
    Module.FinitePresentation.of_finite_of_finitePresentation A B
  let : Module.Projective A B :=
    actualProjective_of_flatGeometricFibres (R := R) B (fun K _ _ _ =>
      algebraTest f p a x K (h K) ha hx)
  apply Flat.SpecMap_iff.mpr
  change (algebraMap A B).Flat
  rw [RingHom.flat_algebraMap_iff]
  infer_instance

end Algebra

variable {R : Type} [CommRing R] {X Y : Scheme.{0}} (f : X ⟶ Y) (p : Y ⟶ test R)
    [IsFinite f] [LocallyOfFiniteType p] [Flat (f ≫ p)] [LocallyOfFinitePresentation (f ≫ p)]

private theorem flatOverAffine {A : Type} [CommRing A] (j : test A ⟶ Y) [IsOpenImmersion j]
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra R K],
      Flat (actualBaseChangedRelativeMap f p (Spec.algebraMap R K))) :
    Flat (pullback.snd f j) := by
  let U := pullback f j
  let a := pullback.fst f j
  let b := pullback.snd f j
  let : IsAffine U := isAffine_of_isAffineHom b
  let B := Γ(U, ⊤)
  let x := U.isoSpec.inv ≫ a
  let : Algebra R A := (Spec.preimage (j ≫ p)).hom.toAlgebra
  let : Algebra A B := (Spec.preimage (U.isoSpec.inv ≫ b)).hom.toAlgebra
  have ha : j ≫ p = Spec.algebraMap R A := (Spec.map_preimage _).symm
  have hb : Spec.algebraMap A B = U.isoSpec.inv ≫ b := Spec.map_preimage _
  have hx : x ≫ f = Spec.algebraMap A B ≫ j := by
    unfold x
    rw [hb, Category.assoc, Category.assoc]
    exact congrArg (fun z => U.isoSpec.inv ≫ z) (pullback.condition (f := f) (g := j))
  have he : IsFinite (Spec.algebraMap A B) := by rw [hb]; infer_instance
  have hv := flatChart f p j x ha hx he h
  rw [hb] at hv
  exact (MorphismProperty.cancel_left_of_respectsIso @Flat U.isoSpec.inv b).mp hv

/-- A finite map between schemes over the same affine base is flat if the original
source is flat and locally finitely presented over the base, the target is locally
of finite type, and every geometric base change of the map is flat. -/
theorem actualFinite_flat_of_geometricBaseChange
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra R K],
      Flat (actualBaseChangedRelativeMap f p (Spec.algebraMap R K))) : Flat f := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat) Y.affineCover).mpr
  exact fun i => flatOverAffine f p (Y.affineCover.f i) h

end WP.AlgebraicGeometry

end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.Prestable WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

section Flat

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    {ρ : Polynomial ℂ →+* R} (f : F.prestable.curve ⟶ Line ℂ R ρ) [IsFinite f]

set_option maxHeartbeats 950000 in
-- The fixed trinion comparison uses the original projective line over the geometric field.
/-- Every finite relative pencil of the given stable curve is flat, also on a
nonnoetherian or nonreduced ground. -/
theorem actualStableFinitePencil_flat (hf : f ≫ toBase ℂ R ρ = F.prestable.projection) :
    Flat f := by
  let p := toBase ℂ R ρ
  let : LocallyOfFiniteType p := by
    let : IsProper (lineStructureMorphism ℂ) :=
      WP.Geometry.ProjectiveLineRigidity.lineStructure_proper ℂ
    exact inferInstanceAs (LocallyOfFiniteType
      (pullback.snd (lineStructureMorphism ℂ) (basePoint ℂ R ρ)))
  let : Flat (f ≫ p) := by rw [show f ≫ p = _ from hf]; exact F.prestable.flat
  let : LocallyOfFinitePresentation (f ≫ p) := by
    rw [show f ≫ p = _ from hf]
    exact F.prestable.lfp
  apply actualFinite_flat_of_geometricBaseChange f p
  intro K _ _ _
  let c := Spec.algebraMap R K
  let q := pullback.snd (f ≫ p) c
  let P : PrestableFieldFibre q g := by
    unfold q
    rw [show f ≫ p = _ from hf]
    exact F.prestable.geometricFibres K c
  let : IsReduced (pullback (f ≫ p) c) := atWorstNodal_isReduced q P.nodal
  let e := (pullbackSymmetry p c).trans
    (actualOriginalRelativeLineFieldComparison (basePoint ℂ R ρ) c)
  let a := actualBaseChangedRelativeMap f p c
  let : IsFinite a := MorphismProperty.of_isPullback (P := @IsFinite)
    (isPullback_actualBaseChangedRelativeMap f p c).flip inferInstance
  exact (MorphismProperty.cancel_right_of_respectsIso @Flat a e.hom).mp
    (actualNodalCurve_finiteProjectiveLineMap_flat q P (a ≫ e.hom))

end Flat

section Change

variable {K R T : Type} [Field K] [CommRing R] [CommRing T]
    {X Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of T)} {q : X ⟶ Spec (CommRingCat.of R)}
    {u : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)} {i : Y ⟶ X}

private theorem compareGround (ρ : Polynomial K →+* R) (b : Spec (CommRingCat.of T) ⟶
    Spec (CommRingCat.of R)) :
    b ≫ basePoint K R ρ = basePoint K T ((Spec.preimage b).hom.comp ρ) := by
  calc
    _ = Spec.map (Spec.preimage b) ≫ basePoint K R ρ := by rw [Spec.map_preimage]
    _ = _ := by rw [basePoint, ← Spec.map_comp]; rfl

set_option maxHeartbeats 1000000 in
-- Retain the first projective projection as well as the map to the new base.
/-- The same two chart preimages are available on any Cartesian change of base. -/
theorem exists_actualFinitePencil_charts_baseChange (H : IsPullback i p q u)
    {ρ : Polynomial K →+* R} (f : X ⟶ Line K R ρ) [IsFinite f]
    (hf : f ≫ toBase K R ρ = q) :
    let σ := (Spec.preimage u).hom.comp ρ
    ∃ e : Y ⟶ Line K T σ, IsFinite e ∧ e ≫ toBase K T σ = p ∧
      ∀ b, e ⁻¹ᵁ (polynomialChart K T σ b).opensRange =
        i ⁻¹ᵁ (f ⁻¹ᵁ (polynomialChart K R ρ b).opensRange) := by
  intro σ
  let r := toBase K R ρ
  let b := basePoint K R ρ
  have H₀ : IsPullback i p (f ≫ r) u := by rw [show f ≫ r = q from hf]; exact H
  have H₁ : IsPullback (pullback.fst r u ≫ toLine K R ρ) (pullback.snd r u)
      (lineStructureMorphism K) (basePoint K T σ) := by
    rw [← compareGround ρ u]
    exact (IsPullback.of_hasPullback r u).paste_horiz
      (IsPullback.of_hasPullback (lineStructureMorphism K) b)
  let a := actualBaseChangedRelativeMap f r u
  let : IsFinite a := MorphismProperty.of_isPullback (P := @IsFinite)
    (isPullback_actualBaseChangedRelativeMap f r u).flip inferInstance
  let e := H₀.isoPullback.hom ≫ a ≫ H₁.isoPullback.hom
  refine ⟨e, inferInstanceAs (IsFinite (H₀.isoPullback.hom ≫ a ≫ H₁.isoPullback.hom)), ?_, ?_⟩
  · change (H₀.isoPullback.hom ≫ a ≫ H₁.isoPullback.hom) ≫
      pullback.snd (lineStructureMorphism K) (basePoint K T σ) = p
    rw [Category.assoc, Category.assoc, H₁.isoPullback_hom_snd,
      show a ≫ pullback.snd r u = _ from actualBaseChangedRelativeMap_snd f r u,
      H₀.isoPullback_hom_snd]
  · intro j
    have h : e ≫ toLine K T σ = i ≫ f ≫ toLine K R ρ := by
      change (H₀.isoPullback.hom ≫ a ≫ H₁.isoPullback.hom) ≫
        pullback.fst (lineStructureMorphism K) (basePoint K T σ) = _
      rw [Category.assoc, Category.assoc, H₁.isoPullback_hom_fst, ← Category.assoc a,
        show a ≫ pullback.fst r u = _ from actualBaseChangedRelativeMap_fst f r u,
        Category.assoc, ← Category.assoc H₀.isoPullback.hom, H₀.isoPullback_hom_fst]
    rw [WP.Geometry.RelativeP1.polynomialChart_range,
      WP.Geometry.RelativeP1.polynomialChart_range]
    exact congrArg (fun h' => h' ⁻¹ᵁ (linePolynomialChart K j).opensRange) h

end Change

end WP.AlgebraicGeometry.MarkedCurves

end
