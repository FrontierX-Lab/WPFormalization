import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalDualNumberDivisorDisplacement
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothCartierTangentLocalReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionModuleMapGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualDualNumberAffineCoverRigidity
import Mathlib.RingTheory.Flat.TorsionFree

/-! A marked infinitesimal automorphism of an original smooth curve
defines a global functional on its actual logarithmic line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TrivSqZeroExt
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open scoped DualNumber nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [X.IsSeparated]
  (q : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 q]
  (I : X.IdealSheafData) [IsReduced I.subscheme]
  [(ideal I.subschemeι).IsQuasicoherent]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)

private abbrev C := pullback q (Spec.algebraMap K K[ε])
private abbrev b := pullback.snd q (Spec.algebraMap K K[ε])
private abbrev logLine := homSheaf X (ideal I.subschemeι) (actualCanonicalModuleAtlasLine F)
private abbrev A (U : X.affineOpens) := Γ(X, U.val)
private abbrev J (U : X.affineOpens) := I.subschemeι.ker.ideal U
private abbrev ground (U : X.affineOpens) := actualAffineMapAlgebra (U.property.fromSpec ≫ q)

omit [X.IsSeparated] [(ideal I.subschemeι).IsQuasicoherent] in
private theorem quotient_reduced (U : X.affineOpens) :
    _root_.IsReduced (A U ⧸ J I U) :=
  let j := actualIdealSheafChartMap I U (J I U) (by rw [J, Scheme.IdealSheafData.ker_subschemeι])
  let : IsReduced (Spec (CommRingCat.of (A U ⧸ J I U))) := isReduced_of_isOpenImmersion j
  (affine_isReduced_iff (CommRingCat.of (A U ⧸ J I U))).mp inferInstance

omit [IsAlgClosed K] [X.IsSeparated] [AlgebraicGeometry.IsReduced I.subscheme]
  [(ideal I.subschemeι).IsQuasicoherent] in
private theorem quotient_finiteType (U : X.affineOpens) :
    let := ground q U
    Algebra.FiniteType K (A U ⧸ J I U) := by
  let := ground q U
  have h : Spec.algebraMap K (A U) = U.property.fromSpec ≫ q := Spec.map_preimage _
  let : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have h₁ : LocallyOfFiniteType (U.property.fromSpec ≫ q) := inferInstance
  have h₂ : LocallyOfFiniteType (Spec.algebraMap K (A U)) := h.symm ▸ h₁
  let : Algebra.FiniteType K (A U) := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h₂)
  infer_instance

omit [X.IsSeparated] [AlgebraicGeometry.IsReduced I.subscheme]
  [(ideal I.subschemeι).IsQuasicoherent] in
private theorem generator_regular_restriction {U V : X.affineOpens}
    (c : A U ≃ₗ[A U] J I U) (h : V.val ≤ U.val) :
    Function.Injective fun z : A V => z * openCoefficientRestriction h (c 1 : A U) := by
  let r := openCoefficientRestriction h
  let : Algebra (A U) (A V) := r.toAlgebra
  let h' : V.val ≤ (𝟙 X) ⁻¹ᵁ U.val := h
  have hr : r.Flat := by
    simpa [r, openCoefficientRestriction, Scheme.Hom.appLE] using
      Scheme.Hom.flat_appLE (𝟙 X) U.property V.property h'
  let : Module.Flat (A U) (A V) := RingHom.flat_algebraMap_iff.mp hr
  have hc : (c 1 : A U) ∈ (A U)⁰ := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro t ht
    apply c.injective
    have he : c t = t • c 1 := by
      rw [← c.map_smul, smul_eq_mul, mul_one]
    apply Subtype.ext
    rw [he, map_zero]
    exact ht
  have hinj := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A V) hc
  intro x y hxy
  apply hinj
  change r (c 1) * x = r (c 1) * y
  simpa only [mul_comm] using hxy

variable (a : C q ≅ C q)
  (ha : actualDualNumberClosedFibre q ≫ a.hom = actualDualNumberClosedFibre q)
  (hBase : a.hom ≫ b q = b q)

private def localD (U : X.affineOpens) :
    let := ground q U
    Derivation K (A U) (A U) :=
  let := ground q U
  actualDualNumberAffineDerivation (actualOriginalAffineDualNumberCoordinateMap q U a ha hBase)
    (fun x => actualOriginalAffineDualNumberCoordinateMap_reduction q U a ha hBase (inl x))

private abbrev DisplacementInIdeal :=
  ∀ (U : X.affineOpens) (x : A U),
    (actualOriginalAffineDualNumberCoordinateMap q U a ha hBase (inl x)).snd ∈ I.ideal U

omit [IsAlgClosed K] [X.IsSeparated] [SmoothOfRelativeDimension 1 q]
  [AlgebraicGeometry.IsReduced I.subscheme] [(ideal I.subschemeι).IsQuasicoherent] in
private theorem localD_mem (hD : DisplacementInIdeal q I a ha hBase)
    (U : X.affineOpens) (x : A U) : localD q a ha hBase U x ∈ J I U := by
  rw [J, Scheme.IdealSheafData.ker_subschemeι]
  exact hD U x

private def localFunctional (hD : DisplacementInIdeal q I a ha hBase) (U : X.affineOpens) {x : X}
    (hU : U.val ≤ (F x).originalOpen) (c : A U ≃ₗ[A U] J I U) :
    Γ(logLine q I F, U.val) →ₗ[A U] Γ(unit X, U.val) :=
  let := quotient_reduced I U
  actualSmoothCartierTangentLocalReadout I.subschemeι F U hU (quotient_finiteType q I U)
    (localD q a ha hBase U) (localD_mem q I a ha hBase hD U) c

private theorem localFunctional_restrict (hD : DisplacementInIdeal q I a ha hBase)
    {U V : X.affineOpens} {x y : X}
    (hU : U.val ≤ (F x).originalOpen) (hV : V.val ≤ (F y).originalOpen)
    (h : V.val ≤ U.val) (c : A U ≃ₗ[A U] J I U) (c' : A V ≃ₗ[A V] J I V)
    (s : Γ(logLine q I F, U.val)) :
    localFunctional q I F a ha hBase hD V hV c' (openModuleRestriction (logLine q I F) h s) =
      openModuleRestriction (unit X) h (localFunctional q I F a ha hBase hD U hU c s) := by
  let := quotient_reduced I U
  let := quotient_reduced I V
  exact actualSmoothCartierTangentLocalReadout_restrict I.subschemeι F U hU
    (quotient_finiteType q I U) (localD q a ha hBase U)
    (localD_mem q I a ha hBase hD U) c hV h (quotient_finiteType q I V)
    (localD q a ha hBase V) (localD_mem q I a ha hBase hD V) c'
    (actualOriginalAffineDualNumber_displacement_restrict q U a ha hBase V h)
    (generator_regular_restriction I c h) s

set_option maxHeartbeats 3000000 in
-- Glue the actual restrictions in the original line and apply the cover detector.
/-- A smooth original curve with no global dual logarithmic section has
no nontrivial first-order automorphism fixing its actual reduced divisor. -/
theorem actualSmoothCartierDualNumberAutomorphism_hom_eq_id
    [(logLine q I F).IsQuasicoherent] [Subsingleton (logLine q I F ⟶ unit X)]
    (hD : DisplacementInIdeal q I a ha hBase) {ι : Type} (U : ι → X.affineOpens)
    (x : ι → X) (hU : ∀ i, (U i).val ≤ (F (x i)).originalOpen)
    (hCover : (⨆ i, (U i).val) = ⊤)
    (frames : ∀ i (W : X.affineOpens), W.val ≤ (U i).val → (A W ≃ₗ[A W] J I W)) :
    a.hom = 𝟙 (C q) := by
  let f (i : ι) := localFunctional q I F a ha hBase hD (U i) (hU i) (frames i (U i) le_rfl)
  have hCompatibility (i j : ι) :
      let W : X.affineOpens := ⟨(U i).val ⊓ (U j).val, (U i).property.inf (U j).property⟩
      ∃ g : Γ(logLine q I F, W.val) →ₗ[A W] Γ(unit X, W.val),
        (∀ s : Γ(logLine q I F, (U i).val),
          g (openModuleRestriction (logLine q I F) inf_le_left s) =
          openModuleRestriction (unit X) inf_le_left (f i s)) ∧
        (∀ t : Γ(logLine q I F, (U j).val),
          g (openModuleRestriction (logLine q I F) inf_le_right t) =
          openModuleRestriction (unit X) inf_le_right (f j t)) := by
    let W : X.affineOpens := ⟨(U i).val ⊓ (U j).val, (U i).property.inf (U j).property⟩
    let c := frames i W inf_le_left
    let g := localFunctional q I F a ha hBase hD W (inf_le_left.trans (hU i)) c
    exact ⟨g,
      localFunctional_restrict q I F a ha hBase hD (hU i)
        (inf_le_left.trans (hU i)) inf_le_left (frames i (U i) le_rfl) c,
      localFunctional_restrict q I F a ha hBase hD (hU j)
        (inf_le_left.trans (hU i)) inf_le_right (frames j (U j) le_rfl) c⟩
  obtain ⟨φ, hφ⟩ := exists_actualModuleHom_of_affineCoverSectionMaps (logLine q I F) (unit X)
    U hCover f hCompatibility
  have hZero (i : ι) : f i = 0 := by
    rw [← hφ i, show φ = 0 from Subsingleton.elim _ _]
    rfl
  apply actualDualNumberAutomorphism_hom_eq_id_of_coverDisplacements q a ha hBase U hCover
  intro i t
  let := ground q (U i)
  let := quotient_reduced I (U i)
  have hd := (actualSmoothCartierTangentLocalReadout_eq_zero_iff I.subschemeι F (U i) (hU i)
    (quotient_finiteType q I (U i)) (localD q a ha hBase (U i))
    (localD_mem q I a ha hBase hD (U i)) (frames i (U i) le_rfl)).mp (hZero i)
  exact DFunLike.congr_fun hd t

end WP.AlgebraicGeometry.MarkedCurves
