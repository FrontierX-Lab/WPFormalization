import Papers.WP.Proof.AlgebraicGeometry.ActualAffineDualNumberSchemePullback
import Papers.WP.Proof.AlgebraicGeometry.ActualDualNumberAffineDerivation
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineDualNumberCoordinateMap
import Papers.WP.Proof.AlgebraicGeometry.ActualDualNumberAutomorphismRestrictChart

/-! Read an original infinitesimal automorphism and its fixed marks on an
arbitrary affine open of the original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

private abbrev scalar := Spec.algebraMap K K[ε]
private abbrev v := pullback.fst q (scalar (K := K))
private abbrev w := pullback.snd q (scalar (K := K))
private abbrev C := pullback q (scalar (K := K))

variable (U : X.affineOpens)

private abbrev A := Γ(X, U.val)
private abbrev chartIncl := U.property.fromSpec
private abbrev chartAlgebra : Algebra K (A U) :=
  actualAffineMapAlgebra (chartIncl U ≫ q)
private abbrev j := pullback.fst (v q) (chartIncl U)
private abbrev s := pullback.snd (v q) (chartIncl U)
private abbrev J := actualOriginalAffineOpenDualNumberPullbackIso q U

private abbrev zeroOnSpec (B : Type) [CommRing B] :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of B[ε]) :=
  Spec.map (CommRingCat.ofHom (R := B[ε]) (S := B) (fstHom B B B).toRingHom)
private abbrev coefficient {B : Type} [CommRing B] [Algebra K B] :
    Spec (CommRingCat.of B[ε]) ⟶ Spec (CommRingCat.of K[ε]) :=
  Spec.map (CommRingCat.ofHom (R := K[ε]) (S := B[ε])
    (actualDualNumberCoefficientMap (Algebra.ofId K B)).toRingHom)

private theorem chart_ground :
    let : Algebra K (A U) := chartAlgebra q U
    chartIncl U ≫ q = Spec.algebraMap K (A U) :=
  (Spec.map_preimage (chartIncl U ≫ q)).symm

private theorem zero_comp_scalar (B : Type) [CommRing B] :
    zeroOnSpec B ≫ Spec.algebraMap B B[ε] = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun _ => rfl

private theorem zero_comp_coefficient {B : Type} [CommRing B] [Algebra K B] :
    zeroOnSpec B ≫ coefficient (K := K) (B := B) = Spec.algebraMap K B ≫ zeroOnSpec K := by
  have h : ((fstHom B B B).restrictScalars K).comp
      (actualDualNumberCoefficientMap (Algebra.ofId K B)) =
      (Algebra.ofId K B).comp (fstHom K K K) := by
    apply DualNumber.algHom_ext
    simp only [AlgHom.comp_apply, actualDualNumberCoefficientMap, DualNumber.lift_apply_eps,
      AlgHom.restrictScalars_apply, fstHom_apply, DualNumber.fst_eps, map_zero]
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom h

/-- The affine dual-number comparison identifies the literal quotient by ε
with the restriction of the original closed fibre to the original open. -/
theorem actualOriginalAffineOpenDualNumber_closedFibre :
    zeroOnSpec (A U) ≫ (J q U).inv ≫ j q U = chartIncl U ≫ actualDualNumberClosedFibre q := by
  let : Algebra K (A U) := chartAlgebra q U
  have h₁ : actualDualNumberClosedFibre q ≫ v q = 𝟙 X :=
    pullback.lift_fst _ _ _
  have h₂ : actualDualNumberClosedFibre q ≫ w q = q ≫ zeroOnSpec K :=
    pullback.lift_snd _ _ _
  have h₃ : j q U ≫ v q = s q U ≫ chartIncl U := pullback.condition
  have h₄ := actualOriginalAffineOpenDualNumberPullbackIso_inv_fst q U
  have h₅ := actualOriginalAffineOpenDualNumberPullbackIso_inv_snd q U
  apply pullback.hom_ext
  · simp only [Category.assoc, h₁, Category.comp_id, h₃]
    rw [← Category.assoc (J q U).inv, h₄, ← Category.assoc, zero_comp_scalar,
      Category.id_comp]
  · simp only [Category.assoc, h₂, h₅]
    rw [zero_comp_coefficient, ← chart_ground q U, Category.assoc]

variable (a : C q ≅ C q)
  (ha : actualDualNumberClosedFibre q ≫ a.hom = actualDualNumberClosedFibre q)
  (hBase : a.hom ≫ w q = w q)

private abbrev L := actualDualNumberAutomorphismRestrictChart q (j q U) a ha

private theorem L_over : (L q U a ha).hom ≫ j q U = j q U ≫ a.hom :=
  actualDualNumberAutomorphismRestrictChart_over q (j q U) a ha

/-- The actual restricted automorphism in the original affine coordinates. -/
def actualOriginalAffineDualNumberAutomorphism :
    Spec (CommRingCat.of (A U)[ε]) ≅ Spec (CommRingCat.of (A U)[ε]) :=
  (J q U).symm ≪≫ L q U a ha ≪≫ J q U

private abbrev b := actualOriginalAffineDualNumberAutomorphism q U a ha

private theorem b_over :
    (b q U a ha).hom ≫ (J q U).inv ≫ j q U =
      (J q U).inv ≫ j q U ≫ a.hom := by
  change ((J q U).inv ≫ (L q U a ha).hom ≫ (J q U).hom) ≫ (J q U).inv ≫ j q U = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc, L_over]

include hBase in
private theorem b_ground :
    let : Algebra K (A U) := chartAlgebra q U
    (b q U a ha).hom ≫ coefficient (K := K) (B := A U) = coefficient (K := K) (B := A U) := by
  let : Algebra K (A U) := chartAlgebra q U
  have hc : (J q U).inv ≫ j q U ≫ w q = coefficient (K := K) (B := A U) :=
    actualOriginalAffineOpenDualNumberPullbackIso_inv_snd q U
  calc
    (b q U a ha).hom ≫ coefficient (K := K) (B := A U) =
        ((b q U a ha).hom ≫ (J q U).inv ≫ j q U) ≫ w q := by
      simp only [Category.assoc, hc]
    _ = coefficient (K := K) (B := A U) := by
      rw [b_over]
      simp only [Category.assoc, hBase, hc]

private theorem b_reduction :
    zeroOnSpec (A U) ≫ (b q U a ha).hom = zeroOnSpec (A U) := by
  apply (cancel_mono ((J q U).inv ≫ j q U)).mp
  rw [Category.assoc, b_over]
  calc
    zeroOnSpec (A U) ≫ (J q U).inv ≫ j q U ≫ a.hom =
        (zeroOnSpec (A U) ≫ (J q U).inv ≫ j q U) ≫ a.hom := by simp only [Category.assoc]
    _ = (chartIncl U ≫ actualDualNumberClosedFibre q) ≫ a.hom := by
      rw [actualOriginalAffineOpenDualNumber_closedFibre]
    _ = _ := by rw [Category.assoc, ha, ← actualOriginalAffineOpenDualNumber_closedFibre]

include a ha hBase in
/-- The actual original local endomorphism pulls back functions as an
algebra homomorphism over the unchanged original base. -/
def actualOriginalAffineDualNumberCoordinateMap :
    let : Algebra K (A U) := chartAlgebra q U
    (A U)[ε] →ₐ[K] (A U)[ε] :=
  let : Algebra K (A U) := chartAlgebra q U
  actualAffineDualNumberCoordinateMap (b q U a ha).hom (b_ground q U a ha hBase)

/-- The original local coordinate map fixes ε. -/
theorem actualOriginalAffineDualNumberCoordinateMap_eps :
    let : Algebra K (A U) := chartAlgebra q U
    actualOriginalAffineDualNumberCoordinateMap q U a ha hBase ε = ε := by
  let : Algebra K (A U) := chartAlgebra q U
  exact actualAffineDualNumberCoordinateMap_eps (b q U a ha).hom (b_ground q U a ha hBase)

/-- Restricting the original automorphism to the closed fibre is reflected
by the identical reduction on the original affine coordinate ring. -/
theorem actualOriginalAffineDualNumberCoordinateMap_reduction (x : (A U)[ε]) :
    let : Algebra K (A U) := chartAlgebra q U
    (actualOriginalAffineDualNumberCoordinateMap q U a ha hBase x).fst = x.fst := by
  let : Algebra K (A U) := chartAlgebra q U
  exact actualAffineDualNumberCoordinateMap_reduction (b q U a ha).hom
    (b_ground q U a ha hBase) (b_reduction q U a ha) x

private abbrev markMap {B : Type} [CommRing B] [Algebra K B] (p : B →ₐ[K] K) :
    Spec (CommRingCat.of K[ε]) ⟶ Spec (CommRingCat.of B[ε]) :=
  Spec.map (CommRingCat.ofHom (R := B[ε]) (S := K[ε])
    (actualDualNumberCoefficientMap p).toRingHom)

private theorem markMap_comp_scalar {B : Type} [CommRing B] [Algebra K B] (p : B →ₐ[K] K) :
    markMap p ≫ Spec.algebraMap B B[ε] =
      scalar (K := K) ≫ Spec.map (CommRingCat.ofHom p.toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change actualDualNumberCoefficientMap p (inl x) = inl (p x)
  exact DualNumber.lift_apply_inl _ _

private theorem markMap_comp_coefficient {B : Type} [CommRing B] [Algebra K B] (p : B →ₐ[K] K) :
    markMap p ≫ coefficient (K := K) (B := B) = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  have h : (actualDualNumberCoefficientMap p).comp
      (actualDualNumberCoefficientMap (Algebra.ofId K B)) = AlgHom.id K K[ε] := by
    apply DualNumber.algHom_ext
    simp only [AlgHom.comp_apply, actualDualNumberCoefficientMap, DualNumber.lift_apply_eps,
      AlgHom.id_apply]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom h

variable (σ : Spec (CommRingCat.of K) ⟶ X) (hσ : σ ≫ q = 𝟙 _)

/-- The literal pullback of the original marked section. -/
def actualDualNumberMarkedSection : Spec (CommRingCat.of K[ε]) ⟶ C q :=
  pullback.lift (scalar (K := K) ≫ σ) (𝟙 _) (by
    rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])

/-- The extended marked section in the original affine dual-number
coordinates is the literal extension of its original evaluation. -/
theorem actualOriginalAffineDualNumber_mark :
    let : Algebra K (A U) := chartAlgebra q U
    ∀ (p : A U →ₐ[K] K) (_ : Spec.map (CommRingCat.ofHom p.toRingHom) ≫ chartIncl U = σ),
      markMap p ≫ (J q U).inv ≫ j q U = actualDualNumberMarkedSection q σ hσ := by
  let : Algebra K (A U) := chartAlgebra q U
  dsimp only
  intro p hp
  have h₁ : actualDualNumberMarkedSection q σ hσ ≫ v q = scalar (K := K) ≫ σ :=
    pullback.lift_fst _ _ _
  have h₂ : actualDualNumberMarkedSection q σ hσ ≫ w q = 𝟙 _ :=
    pullback.lift_snd _ _ _
  have h₃ : j q U ≫ v q = s q U ≫ chartIncl U := pullback.condition
  have h₄ := actualOriginalAffineOpenDualNumberPullbackIso_inv_fst q U
  have h₅ := actualOriginalAffineOpenDualNumberPullbackIso_inv_snd q U
  apply pullback.hom_ext
  · simp only [Category.assoc, h₁, h₃]
    rw [← Category.assoc (J q U).inv, h₄, ← Category.assoc, markMap_comp_scalar,
      Category.assoc, hp]
  · simp only [Category.assoc, h₂, h₅, markMap_comp_coefficient]

/-- If the original infinitesimal automorphism fixes the actual pullback
mark, its local first-order displacement vanishes at that same mark. -/
theorem actualOriginalAffineDualNumber_displacement_at_mark
    (hFix : actualDualNumberMarkedSection q σ hσ ≫ a.hom =
      actualDualNumberMarkedSection q σ hσ) :
    let : Algebra K (A U) := chartAlgebra q U
    ∀ (p : A U →ₐ[K] K) (_ : Spec.map (CommRingCat.ofHom p.toRingHom) ≫ chartIncl U = σ)
      (x : A U),
      p ((actualOriginalAffineDualNumberCoordinateMap q U a ha hBase (inl x)).snd) = 0 := by
  let : Algebra K (A U) := chartAlgebra q U
  dsimp only
  intro p hp x
  have hMark := actualOriginalAffineDualNumber_mark q U σ hσ p hp
  have h : markMap p ≫ (b q U a ha).hom = markMap p := by
    apply (cancel_mono ((J q U).inv ≫ j q U)).mp
    rw [Category.assoc, b_over]
    calc
      markMap p ≫ (J q U).inv ≫ j q U ≫ a.hom =
          (markMap p ≫ (J q U).inv ≫ j q U) ≫ a.hom := by simp only [Category.assoc]
      _ = actualDualNumberMarkedSection q σ hσ := by rw [hMark, hFix]
      _ = _ := hMark.symm
  exact actualAffineDualNumberCoordinateMap_displacement_at_mark (b q U a ha).hom
    (b_ground q U a ha hBase) p h x

section Restriction

private abbrev changeMap {B D : Type} [CommRing B] [CommRing D] [Algebra K B] [Algebra K D]
    (g : B →ₐ[K] D) : Spec (CommRingCat.of D[ε]) ⟶ Spec (CommRingCat.of B[ε]) :=
  Spec.map (CommRingCat.ofHom (R := B[ε]) (S := D[ε])
    (actualDualNumberCoefficientMap g).toRingHom)

private theorem changeMap_comp_scalar {B D : Type} [CommRing B] [CommRing D]
    [Algebra K B] [Algebra K D] (g : B →ₐ[K] D) :
    changeMap g ≫ Spec.algebraMap B B[ε] =
      Spec.algebraMap D D[ε] ≫ Spec.map (CommRingCat.ofHom g.toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change actualDualNumberCoefficientMap g (inl x) = inl (g x)
  exact DualNumber.lift_apply_inl _ _

private theorem changeMap_comp_coefficient {B D : Type} [CommRing B] [CommRing D]
    [Algebra K B] [Algebra K D] (g : B →ₐ[K] D) :
    changeMap g ≫ coefficient (K := K) (B := B) = coefficient (K := K) (B := D) := by
  rw [← Spec.map_comp]
  have h : (actualDualNumberCoefficientMap g).comp
      (actualDualNumberCoefficientMap (Algebra.ofId K B)) =
      actualDualNumberCoefficientMap (Algebra.ofId K D) := by
    apply DualNumber.algHom_ext
    simp only [AlgHom.comp_apply, actualDualNumberCoefficientMap, DualNumber.lift_apply_eps]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom h

variable (V : X.affineOpens)

private theorem changeMap_over_chart :
    let : Algebra K (A U) := chartAlgebra q U
    let : Algebra K (A V) := chartAlgebra q V
    ∀ (g : A U →ₐ[K] A V)
      (_ : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ chartIncl U = chartIncl V),
      changeMap g ≫ (J q U).inv ≫ j q U = (J q V).inv ≫ j q V := by
  let : Algebra K (A U) := chartAlgebra q U
  let : Algebra K (A V) := chartAlgebra q V
  dsimp only
  intro g hg
  have h₁ : j q U ≫ v q = s q U ≫ chartIncl U := pullback.condition
  have h₂ : j q V ≫ v q = s q V ≫ chartIncl V := pullback.condition
  have hU₁ := actualOriginalAffineOpenDualNumberPullbackIso_inv_fst q U
  have hV₁ := actualOriginalAffineOpenDualNumberPullbackIso_inv_fst q V
  have hU₂ := actualOriginalAffineOpenDualNumberPullbackIso_inv_snd q U
  have hV₂ := actualOriginalAffineOpenDualNumberPullbackIso_inv_snd q V
  apply pullback.hom_ext
  · simp only [Category.assoc, h₁, h₂]
    rw [← Category.assoc (J q U).inv, hU₁, ← Category.assoc (J q V).inv, hV₁,
      ← Category.assoc (changeMap g), changeMap_comp_scalar, Category.assoc, hg]
  · simp only [Category.assoc, hU₂, hV₂, changeMap_comp_coefficient]

set_option maxHeartbeats 1600000 in
-- The equality uses the genuine affine coordinates on both pullbacks of original charts.
/-- The coordinate ring map of the original infinitesimal automorphism
commutes with every actual affine restriction. -/
theorem actualOriginalAffineDualNumberCoordinateMap_naturality :
    let : Algebra K (A U) := chartAlgebra q U
    let : Algebra K (A V) := chartAlgebra q V
    ∀ (g : A U →ₐ[K] A V)
      (_ : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ chartIncl U = chartIncl V),
      (actualDualNumberCoefficientMap g).comp
          (actualOriginalAffineDualNumberCoordinateMap q U a ha hBase) =
        (actualOriginalAffineDualNumberCoordinateMap q V a ha hBase).comp
          (actualDualNumberCoefficientMap g) := by
  let : Algebra K (A U) := chartAlgebra q U
  let : Algebra K (A V) := chartAlgebra q V
  dsimp only
  intro g hg
  have hChart := changeMap_over_chart q U V g hg
  have hA := b_over q U a ha
  have hB := b_over q V a ha
  have h : changeMap g ≫ (b q U a ha).hom = (b q V a ha).hom ≫ changeMap g := by
    apply (cancel_mono ((J q U).inv ≫ j q U)).mp
    calc
      (changeMap g ≫ (b q U a ha).hom) ≫ (J q U).inv ≫ j q U =
          (changeMap g ≫ (J q U).inv ≫ j q U) ≫ a.hom := by
        simpa only [Category.assoc] using congrArg (changeMap g ≫ ·) hA
      _ = ((J q V).inv ≫ j q V) ≫ a.hom := congrArg (· ≫ a.hom) hChart
      _ = (b q V a ha).hom ≫ (J q V).inv ≫ j q V := by
        simpa only [Category.assoc] using hB.symm
      _ = ((b q V a ha).hom ≫ changeMap g) ≫ (J q U).inv ≫ j q U := by
        rw [Category.assoc, hChart]
  let u := actualOriginalAffineDualNumberCoordinateMap q U a ha hBase
  let f := actualOriginalAffineDualNumberCoordinateMap q V a ha hBase
  let t := actualDualNumberCoefficientMap g
  have hR : CommRingCat.ofHom u.toRingHom ≫ CommRingCat.ofHom t.toRingHom =
      CommRingCat.ofHom t.toRingHom ≫ CommRingCat.ofHom f.toRingHom := by
    apply Spec.map_injective
    have hSpecU : Spec.map (CommRingCat.ofHom u.toRingHom) = (b q U a ha).hom :=
      actualAffineDualNumberCoordinateMap_spec (b q U a ha).hom (b_ground q U a ha hBase)
    have hSpecV : Spec.map (CommRingCat.ofHom f.toRingHom) = (b q V a ha).hom :=
      actualAffineDualNumberCoordinateMap_spec (b q V a ha).hom (b_ground q V a ha hBase)
    rw [Spec.map_comp, Spec.map_comp, hSpecU, hSpecV]
    exact h
  exact AlgHom.ext fun x => ConcreteCategory.congr_hom hR x

/-- The original restriction of functions is linear over the original field
action read from the scheme projection. -/
def actualOriginalAffineOpenRestrictionAlgHom (hVU : V.val ≤ U.val) :
    let : Algebra K (A U) := chartAlgebra q U
    let : Algebra K (A V) := chartAlgebra q V
    A U →ₐ[K] A V := by
  let : Algebra K (A U) := chartAlgebra q U
  let : Algebra K (A V) := chartAlgebra q V
  let r := X.presheaf.map (homOfLE hVU).op
  have hc : Spec.map r ≫ chartIncl U = chartIncl V :=
    U.property.map_fromSpec V.property (homOfLE hVU).op
  have hg : Spec.preimage (chartIncl V ≫ q) = Spec.preimage (chartIncl U ≫ q) ≫ r := by
    rw [← hc, Category.assoc, Spec.preimage_comp, Spec.preimage_map]
  refine { toRingHom := r.hom, commutes' := fun k => ?_ }
  exact (ConcreteCategory.congr_hom hg k).symm

/-- The affine coefficient restrictions of the actual first-order
displacement are the original restrictions of functions. -/
theorem actualOriginalAffineDualNumber_displacement_restrict (hVU : V.val ≤ U.val) (x : A U) :
    let : Algebra K (A U) := chartAlgebra q U
    let : Algebra K (A V) := chartAlgebra q V
    let r := actualOriginalAffineOpenRestrictionAlgHom q U V hVU
    r ((actualOriginalAffineDualNumberCoordinateMap q U a ha hBase (inl x)).snd) =
      (actualOriginalAffineDualNumberCoordinateMap q V a ha hBase (inl (r x))).snd := by
  let : Algebra K (A U) := chartAlgebra q U
  let : Algebra K (A V) := chartAlgebra q V
  let r := actualOriginalAffineOpenRestrictionAlgHom q U V hVU
  have hr : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ chartIncl U = chartIncl V :=
    U.property.map_fromSpec V.property (homOfLE hVU).op
  have hn := actualOriginalAffineDualNumberCoordinateMap_naturality q U a ha hBase V r hr
  have h := DFunLike.congr_fun hn (inl x)
  have hin (y : A U) : actualDualNumberCoefficientMap r (inl y) = inl (r y) := by
    exact DualNumber.lift_apply_inl _ _
  have hRead (y : (A U)[ε]) : (actualDualNumberCoefficientMap r y).snd = r y.snd := by
    rw [actualDualNumberCoefficientMap, DualNumber.lift_apply_apply, snd_add, DualNumber.snd_mul]
    simp
  have hs := congrArg (fun y : (A V)[ε] => y.snd) h
  simpa only [AlgHom.comp_apply, hin, hRead] using hs

end Restriction

private def originalAffineOpenCover (X : Scheme.{0}) : X.OpenCover where
  I₀ := X.affineOpens
  X U := Spec (Γ(X, U.val))
  f U := U.property.fromSpec
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, inferInstance⟩
    obtain ⟨U, hU, hx, _⟩ :=
      exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) (by trivial)
    refine ⟨⟨U, hU⟩, ?_⟩
    rw [hU.range_fromSpec]
    exact hx

/-- The original infinitesimal automorphism is determined by its actual
affine coordinate maps. -/
theorem actualDualNumberAutomorphism_hom_eq_id_of_affineCoordinateMaps
    (hIdentity : ∀ V : X.affineOpens,
      let : Algebra K (A V) := chartAlgebra q V
      actualOriginalAffineDualNumberCoordinateMap q V a ha hBase = AlgHom.id K (A V)[ε]) :
    a.hom = 𝟙 (C q) := by
  apply Scheme.Cover.hom_ext ((originalAffineOpenCover X).pullback₁ (v q))
  intro V
  change j q V ≫ a.hom = j q V ≫ 𝟙 _
  let : Algebra K (A V) := chartAlgebra q V
  have hV := hIdentity V
  have hb : (b q V a ha).hom = 𝟙 _ := by
    have hh := actualAffineDualNumberCoordinateMap_spec
      (b q V a ha).hom (b_ground q V a ha hBase)
    change Spec.map (CommRingCat.ofHom
      (actualOriginalAffineDualNumberCoordinateMap q V a ha hBase).toRingHom) = _ at hh
    rw [hV] at hh
    exact hh.symm.trans (Spec.map_id _)
  have h := b_over q V a ha
  rw [hb, Category.id_comp] at h
  simpa only [Category.comp_id] using
    (cancel_epi (J q V).inv).mp h.symm

/-- If the affine first-order displacements all vanish, then the
infinitesimal automorphism of the original family is the identity. -/
theorem actualDualNumberAutomorphism_hom_eq_id_of_affineDisplacements {L : Type} [Field L]
    (f : X ⟶ Spec (CommRingCat.of L)) (e : C f ≅ C f)
    (hReduction : actualDualNumberClosedFibre f ≫ e.hom = actualDualNumberClosedFibre f)
    (hGround : e.hom ≫ w f = w f)
    (hDisplacement : ∀ (V : X.affineOpens) (x : A V),
      (actualOriginalAffineDualNumberCoordinateMap f V e hReduction hGround (inl x)).snd = 0) :
    e.hom = 𝟙 (C f) := by
  refine actualDualNumberAutomorphism_hom_eq_id_of_affineCoordinateMaps f e hReduction hGround ?_
  intro V
  let : Algebra L (A V) := chartAlgebra f V
  let φ := actualOriginalAffineDualNumberCoordinateMap f V e hReduction hGround
  have hφ (x : A V) : (φ (inl x)).fst = x :=
    actualOriginalAffineDualNumberCoordinateMap_reduction f V e hReduction hGround (inl x)
  have hε : φ (ε : (A V)[ε]) = ε :=
    actualOriginalAffineDualNumberCoordinateMap_eps f V e hReduction hGround
  have hZero : actualDualNumberAffineDerivation φ hφ = 0 := by
    apply Derivation.ext
    exact hDisplacement V
  exact actualDualNumberAffine_eq_id_of_derivation_zero φ hφ hε hZero

end WP.AlgebraicGeometry.MarkedCurves
