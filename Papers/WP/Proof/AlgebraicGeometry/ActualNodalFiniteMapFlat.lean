import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveFiniteProjectiveLineMap
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.JacobsonSpace

/-! The actual finite projection of an original reduced nodal curve is flat
on its two original affine polynomial charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

private theorem finiteIntegralCurve_dominant (f : X ⟶ projectiveLine K)
    [IsIntegral X] [IsFinite f] (hDim : topologicalKrullDim X = 1) : IsDominant f := by
  let : IsIntegral (projectiveLine K) :=
    WP.Geometry.ProjectiveLineGeometry.projectiveLine_integral K
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (f ≫ lineStructureMorphism K)
  have hDistinct : ∃ x y : X, f x ≠ f y := by
    by_contra! heq
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hSet : f ⁻¹' ({f x} : Set (projectiveLine K)) = Set.univ :=
      Set.eq_univ_of_forall fun y => heq y x
    let : Finite X := Set.finite_univ_iff.mp (hSet ▸ f.finite_preimage_singleton (f x))
    have hzero := topologicalKrullDim_zero_of_discreteTopology ↥X
    rw [hDim] at hzero
    norm_num at hzero
  obtain ⟨x, y, hxy⟩ := hDistinct
  exact actualIntegralCurve_properNonconstant_isDominant f (line_dimension K).le hxy

private theorem dense_preimage (f : X ⟶ projectiveLine K) [IsFinite f]
    (hDim : ∀ (C : Set X) (hC : C ∈ irreducibleComponents X),
      topologicalKrullDim
        (vanishingIdeal (⟨C, isClosed_of_mem_irreducibleComponents C hC⟩ : Closeds X)).subscheme =
        1) (U : (projectiveLine K).Opens) (hU : (U : Set (projectiveLine K)).Nonempty) :
    Dense (f ⁻¹' (U : Set (projectiveLine K))) := by
  intro x
  have hx : x ∈ ⋃₀ irreducibleComponents X := by
    rw [sUnion_irreducibleComponents]
    trivial
  obtain ⟨C, hC, hxC⟩ := hx
  let C₀ : Closeds X := ⟨C, isClosed_of_mem_irreducibleComponents C hC⟩
  let I := vanishingIdeal C₀
  let i := I.subschemeι
  have hi : Set.range i = C := I.range_subschemeι
  let : IsReduced I.subscheme := vanishingIdeal_subscheme_isReduced C₀
  let : IsIntegral I.subscheme := actualReducedClosedComponent_isIntegral i (hi.symm ▸ hC)
  let : IsFinite (i ≫ f) := inferInstanceAs (IsFinite (i ≫ f))
  let : IsDominant (i ≫ f) := finiteIntegralCurve_dominant (i ≫ f) (hDim C hC)
  have hd : Dense (Set.range (i ≫ f)) := (i ≫ f).denseRange
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hd.exists_mem_open U.isOpen hU
  have hPre : IsOpen ((i ≫ f) ⁻¹' (U : Set (projectiveLine K))) :=
    U.isOpen.preimage (i ≫ f).continuous
  have hDense := hPre.dense ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := (hi.symm ▸ hxC : x ∈ Set.range i)
  apply closure_minimal _ (isClosed_closure.preimage i.continuous) (hDense z)
  intro w hw
  exact subset_closure hw

private theorem localize_section_isUnit {Y : Scheme.{0}} (a : Γ(Y, ⊤)) :
    IsUnit ((Y.basicOpen a).ι.appTop a) := by
  let U := Y.basicOpen a
  have h : U.ι.appTop a = U.topIso.inv (Y.presheaf.map (homOfLE le_top).op a) := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv,
      ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  exact h.symm ▸ (Y.toRingedSpace.isUnit_res_basicOpen a).map U.topIso.inv.hom

private theorem polynomialChart_flat {Y : Scheme.{0}} [IsAffine Y] [IsReduced Y]
    (g : Y ⟶ Spec (CommRingCat.of (Polynomial K)))
    (hDense : ∀ a : Polynomial K, a ≠ 0 →
      Dense (g ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum (Polynomial K))))) :
    Flat g := by
  let R := CommRingCat.of (Polynomial K)
  let S := Γ(Y, ⊤)
  let φ : R ⟶ S := (Scheme.ΓSpecIso R).inv ≫ g.appTop
  let : Algebra (Polynomial K) S := φ.hom.toAlgebra
  let : Module.IsTorsionFree (Polynomial K) S := Module.IsTorsionFree.of_smul_eq_zero (by
    intro a c h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      let U := Y.basicOpen (φ a)
      have hU : U = g ⁻¹ᵁ PrimeSpectrum.basicOpen a := by
        change Y.basicOpen (g.appTop ((Scheme.ΓSpecIso R).inv a)) = _
        rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
      have hD : Dense (U : Set Y) := hU.symm ▸ hDense a ha
      let : IsDominant U.ι := Opens.isDominant_ι hD
      let : IsSchemeTheoreticallyDominant U.ι :=
        IsSchemeTheoreticallyDominant.of_isDominant U.ι
      let : IsAffine U.toScheme := (isAffineOpen_top Y).basicOpen _
      let : IsAffineHom U.ι := inferInstance
      have hI : Function.Injective U.ι.appTop := U.ι.app_injective ⊤
      have hUnit : IsUnit (U.ι.appTop (φ a)) := localize_section_isUnit (φ a)
      change φ a * c = 0 at h
      have hp := congrArg (fun s : S => U.ι.appTop s) h
      rw [map_mul, map_zero] at hp
      apply hI
      rw [map_zero]
      exact hUnit.mul_left_cancel (hp.trans (mul_zero _).symm))
  have hFlat : φ.hom.Flat := by
    rw [← RingHom.algebraMap_toAlgebra φ.hom, RingHom.flat_algebraMap_iff]
    infer_instance
  apply (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mpr
  exact ((HasRingHomProperty.isLocal_ringHomProperty @Flat).respectsIso.cancel_left_isIso
    (Scheme.ΓSpecIso R).inv g.appTop).mp hFlat

set_option maxHeartbeats 1300000 in
-- Flatness is checked on the original two polynomial charts; their dense opens meet every component.
/-- Every finite map of an original reduced prestable field fibre to the
projective line is flat, including when the source is reducible. -/
theorem actualNodalCurve_finiteProjectiveLineMap_flat [IsAlgClosed K] [IsReduced X]
    {genus : ℕ} (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q genus)
    (f : X ⟶ projectiveLine K) [IsFinite f] : Flat f := by
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  have hDim (C : Set X) (hC : C ∈ irreducibleComponents X) :
      topologicalKrullDim
        (vanishingIdeal (⟨C, isClosed_of_mem_irreducibleComponents C hC⟩ : Closeds X)).subscheme =
        1 := by
    let C₀ : Closeds X := ⟨C, isClosed_of_mem_irreducibleComponents C hC⟩
    let I := vanishingIdeal C₀
    let : IsReduced I.subscheme := vanishingIdeal_subscheme_isReduced C₀
    have hI : Set.range I.subschemeι ∈ irreducibleComponents X := I.range_subschemeι.symm ▸ hC
    exact actualNodal_closedComponent_dimension_eq_one q F.nodal I.subschemeι hI
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat) (lineTwoChartCover K)).mpr
  intro b
  let j := linePolynomialChart K b
  let g := pullback.snd f j
  let p := pullback.fst f j
  change Flat g
  let : IsOpenImmersion p := inferInstanceAs (IsOpenImmersion (pullback.fst f j))
  let : IsReduced (pullback f j) := isReduced_of_isOpenImmersion p
  let : IsAffine (pullback f j) := isAffine_of_isAffineHom g
  apply polynomialChart_flat g
  intro a ha
  let D := PrimeSpectrum.basicOpen a
  let U := j ''ᵁ D
  let x : PrimeSpectrum (Polynomial K) := ⊥
  have haD : x ∈ D := by
    change a ∉ (⊥ : Ideal (Polynomial K))
    simpa using ha
  have hU : (U : Set (projectiveLine K)).Nonempty := ⟨_, ⟨x, haD, rfl⟩⟩
  have hd := (dense_preimage f hDim U hU).preimage p.isOpenMap
  have hPre : p ⁻¹ᵁ (f ⁻¹ᵁ U) = g ⁻¹ᵁ D := by
    rw [← Scheme.Hom.comp_preimage, show p ≫ f = g ≫ j from pullback.condition,
      Scheme.Hom.comp_preimage, j.preimage_image_eq]
  change Dense (↑(g ⁻¹ᵁ D) : Set ↥(pullback f j))
  exact hPre ▸ hd

/-- On each of the two original polynomial charts, the actual source
coordinate algebra of a finite flat map is finite free over the polynomial ring. -/
theorem actualFiniteFlatProjectiveLine_polynomialChart_finiteFree
    (f : X ⟶ projectiveLine K) [IsFinite f] [Flat f] (b : Bool) :
    let g := pullback.snd f (linePolynomialChart K b)
    let S := Γ(pullback f (linePolynomialChart K b), ⊤)
    letI := (((Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv ≫ g.appTop).hom).toAlgebra
    Module.Finite (Polynomial K) S ∧ Module.Free (Polynomial K) S := by
  let R := CommRingCat.of (Polynomial K)
  let S := Γ(pullback f (linePolynomialChart K b), ⊤)
  let g := pullback.snd f (linePolynomialChart K b)
  let : IsAffine (pullback f (linePolynomialChart K b)) := isAffine_of_isAffineHom g
  let φ : R ⟶ S := (Scheme.ΓSpecIso R).inv ≫ g.appTop
  let : Algebra (Polynomial K) S := φ.hom.toAlgebra
  let : Module.Finite (Polynomial K) S :=
    RingHom.Finite.comp g.finite_appTop (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).surjective)
  have hFlat : φ.hom.Flat :=
    ((HasRingHomProperty.isLocal_ringHomProperty @Flat).respectsIso.cancel_left_isIso
      (Scheme.ΓSpecIso R).inv g.appTop).mpr g.flat_appTop
  let : Module.Flat (Polynomial K) S := hFlat
  exact ⟨inferInstance, inferInstance⟩

/-- The whole actual reduced prestable fibre admits an actual finite flat
projection to the projective line over its original ground field. -/
theorem exists_actualNodalCurve_finiteFlatProjectiveLineMap [IsAlgClosed K] [IsReduced X]
    {genus : ℕ} (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q genus) :
    ∃ f : X ⟶ projectiveLine K, f ≫ lineStructureMorphism K = q ∧ IsFinite f ∧ Flat f := by
  obtain ⟨f, hf, hFinite⟩ := exists_actualNodalCurve_finiteProjectiveLineMap q F
  let : IsFinite f := hFinite
  exact ⟨f, hf, hFinite, actualNodalCurve_finiteProjectiveLineMap_flat q F f⟩

end WP.AlgebraicGeometry.MarkedCurves
