import Papers.WP.Proof.AlgebraicGeometry.ActualGenusOneInverseParameterObstruction
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedOpenEvaluationScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointFieldIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechQuotientComparison

/-! Nonzero geometric obstruction of the inverse parameter on the original marked charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [CharZero K] [IsAlgClosed K] [Algebra R K]

private abbrev fibreMap := Spec.map (CommRingCat.ofHom (algebraMap R K))

set_option maxHeartbeats 2300000 in
-- The two exact evaluation kernels belong to the same original Cartesian marked chart.
/-- The literal inverse parameter on the original overlap remains outside the two-open
difference image on its actual genus-one geometric fibre. -/
theorem actualStableOnePoint_inverseParameter_geometric_not_mem_difference
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1)
    (U V : F.prestable.curve.Opens) (hU : IsAffineOpen U) (hCover : U ⊔ V = ⊤)
    (hV : (V : Set F.prestable.curve) = (Set.range (F.prestable.marks 0))ᶜ)
    (hs : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ F.prestable.marks 0 ⁻¹ᵁ U)
    (t : Γ(F.prestable.curve, U))
    (hKer : RingHom.ker (actualMarkedOpenEvaluation (F.prestable.marks 0) U hs) = Ideal.span {t})
    (w : Γ(F.prestable.curve, U ⊓ V))
    (hInv : actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t * w = 1) :
    let ι := fibreMap (R := R) (K := K)
    let q := F.prestable.projection
    let g := pullback.fst q ι
    let p := pullback.snd q ι
    let O (i : Bool) := if i then g ⁻¹ᵁ V else g ⁻¹ᵁ U
    g.app (U ⊓ V) w ∉
      (actualTwoOpenDifference (affineGroundStructureModuleSheaf p) O).range := by
  let ι := fibreMap (R := R) (K := K)
  let X := F.prestable.curve
  let q := F.prestable.projection
  let Y := pullback q ι
  let g := pullback.fst q ι
  let p := pullback.snd q ι
  let G := cartesianStableFamily F ι
  let σ : Spec (CommRingCat.of R) ⟶ X := F.prestable.marks (0 : Fin 1)
  let τ : Spec (CommRingCat.of K) ⟶ Y := G.prestable.marks (0 : Fin 1)
  let U₀ := g ⁻¹ᵁ U
  let V₀ := g ⁻¹ᵁ V
  let O (i : Bool) := if i then V₀ else U₀
  let H := IsPullback.of_hasPullback q ι
  let Hmark := actualStableMarkedSection_baseChange_isPullback F ι 0
  let fibre := F.prestable.geometricFibres K ι
  let : IsProper p := fibre.proper
  let : Module.Finite K (nativeStructureCohomology p 1) := fibre.finiteH1
  let : IsIntegral Y := actualStableOnePointField_isIntegral G
  let : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have hU₀ : IsAffineOpen U₀ := hU.preimage g
  have hPre : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ τ ⁻¹ᵁ U₀ := by
    have hTop : σ ⁻¹ᵁ U = ⊤ := top_unique hs
    change ⊤ ≤ τ ⁻¹ᵁ (g ⁻¹ᵁ U)
    rw [← Scheme.Hom.comp_preimage, Hmark.w, Scheme.Hom.comp_preimage, hTop,
      Scheme.Hom.preimage_top]
  have hτRange : Set.range τ ⊆ Set.range U₀.ι := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨τ z, hPre (Opens.mem_top z)⟩, rfl⟩
  let j := IsOpenImmersion.lift U₀.ι τ hτRange
  have hj : j ≫ U₀.ι = τ := IsOpenImmersion.lift_fac _ _ _
  have hj₀ : j ≫ U₀.ι ≫ p = 𝟙 _ := by
    rw [← Category.assoc, hj]
    exact G.prestable.section_eq 0
  have hRange : Set.range τ = g ⁻¹' Set.range σ :=
    (range_eq_range_of_surjective τ (pullback.fst g σ) Hmark.isoPullback.hom
      Hmark.isoPullback_hom_fst).trans
      (Scheme.Pullback.range_fst (f := g) (g := σ))
  have hV₀ : (V₀ : Set Y) = (Set.range (j ≫ U₀.ι))ᶜ := by
    change g ⁻¹' (V : Set X) = _
    rw [hV, Set.preimage_compl, hj]
    exact congrArg (fun D : Set Y => Dᶜ) hRange.symm
  have hCover₀ : U₀ ⊔ V₀ = ⊤ := by
    let P (i : Bool) := if i then V else U
    have hP : iSup P = ⊤ := by simpa [P, iSup_bool_eq, sup_comm] using hCover
    simpa [P, iSup_bool_eq, sup_comm, U₀, V₀] using g.iSup_preimage_eq_top hP
  let t₀ := g.app U t
  have hKer₀ : RingHom.ker (U₀.topIso.inv ≫ j.appTop).hom = Ideal.span {t₀} := by
    have h := actualMarkedOpenEvaluation_scalarKernel H σ (F.prestable.section_eq 0)
      τ (G.prestable.section_eq 0) Hmark.w U hU hs hPre t hKer
    have hΓ : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of K)).hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).hom).injective
    rw [actualMarkedOpenEvaluation_factorization τ U₀ hPre j hj, ← Category.assoc,
      CommRingCat.hom_comp, RingHom.ker_comp_of_injective _ hΓ] at h
    exact h
  let r : Γ(X, U ⊓ V) ⟶ Γ(Y, U₀ ⊓ V₀) := g.app (U ⊓ V)
  let w₀ := r w
  have hInv₀ :
      actualPoleRestrict (show U₀ ⊓ V₀ ≤ U₀ from inf_le_left) t₀ * w₀ = 1 := by
    have ht :
        r (actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t) =
          actualPoleRestrict (show U₀ ⊓ V₀ ≤ U₀ from inf_le_left) t₀ :=
      ConcreteCategory.congr_hom (g.naturality
        (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op) t
    calc
      _ = r (actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t * w) := by
        change actualPoleRestrict (show U₀ ⊓ V₀ ≤ U₀ from inf_le_left) t₀ * r w = _
        rw [map_mul, ht]
      _ = 1 := by rw [hInv, map_one]
  change w₀ ∉ (actualTwoOpenDifference (affineGroundStructureModuleSheaf p) O).range
  exact actualGenusOne_inverseParameter_not_mem_twoOpenDifference_range p fibre.dimension
    fibre.genus U₀ V₀ hU₀ hCover₀ j hj₀ hV₀ t₀ hKer₀ w₀ hInv₀ _ (fun _ _ => rfl)

end WP.AlgebraicGeometry.MarkedCurves
