import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFreeReducedFibreDiscriminant
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFiniteMapDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSingularLocusFinite
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSpecialPoints

/-! Reduced scheme fibres of a finite projection of the original nodal curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

private theorem originalAffinePoint_inj :
    Function.Injective (fun a : K => affinePoint K a (IsLocalRing.closedPoint K)) := by
  let j := linePolynomialChart K false
  let p (a : K) := Spec.map (CommRingCat.ofHom (evalRingHom a)) (IsLocalRing.closedPoint K)
  intro a b h
  change j (p a) = j (p b) at h
  have e := j.isOpenEmbedding.injective h
  have ht : Polynomial.X - C a ∈ (p a).asIdeal := by
    change (Polynomial.X - C a).eval a ∈ IsLocalRing.maximalIdeal K
    rw [eval_sub, eval_X, eval_C, sub_self]
    exact Ideal.zero_mem _
  rw [e] at ht
  change (Polynomial.X - C a).eval b ∈ IsLocalRing.maximalIdeal K at ht
  rw [eval_sub, eval_X, eval_C, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, sub_eq_zero] at ht
  exact ht.symm

variable [CharZero K]

set_option maxHeartbeats 1500000 in
-- Compare the canonical pullback over K[t] with the original projective-line fibre at a.
/-- For every finite flat projection of the original reduced scheme, all but
finitely many affine coordinates have reduced scheme-theoretic fibre. -/
theorem actualFiniteFlatProjectiveLine_reduced_affineFibres
    (f : X ⟶ projectiveLine K) [IsFinite f] [Flat f] [IsReduced X] :
    ∃ bad : Set K, bad.Finite ∧ ∀ a ∉ bad, IsReduced (pullback f (affinePoint K a)) := by
  let j := linePolynomialChart K false
  let Y := pullback f j
  let p := pullback.snd f j
  let : IsAffine Y := isAffine_of_isAffineHom p
  let : IsReduced Y := isReduced_of_isOpenImmersion (pullback.fst f j)
  let S := Γ(Y, ⊤)
  let : Algebra (Polynomial K) S := (affineGroundConstants p ⊤).hom.toAlgebra
  have ht : affineGroundConstants p ⊤ = affineGroundConstantsTop p :=
    congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv ≫ w) p.appLE_eq_app
  have hS : Module.Finite (Polynomial K) S ∧ Module.Free (Polynomial K) S := by
    change letI := (affineGroundConstants p ⊤).hom.toAlgebra
           Module.Finite (Polynomial K) S ∧ Module.Free (Polynomial K) S
    rw [ht]
    exact actualFiniteFlatProjectiveLine_polynomialChart_finiteFree f false
  let : Module.Finite (Polynomial K) S := hS.1
  let : Module.Free (Polynomial K) S := hS.2
  obtain ⟨bad, hb, good⟩ := actualFiniteFreeReduced_polynomial_fibres K S
  refine ⟨bad, hb, fun a ha => ?_⟩
  let : Algebra (Polynomial K) K := (evalRingHom a).toAlgebra
  let t := Spec.algebraMap (Polynomial K) K
  let Z := pullback p t
  let : IsAffine Z := isAffine_of_isAffineHom (pullback.snd p t)
  let : _root_.IsReduced (K ⊗[Polynomial K] S) := good a ha
  let : Algebra K Γ(Z, pullback.fst p t ⁻¹ᵁ ⊤) :=
    (affineGroundConstants (pullback.snd p t) (pullback.fst p t ⁻¹ᵁ ⊤)).hom.toAlgebra
  let e := affineSectionTensorEquiv (IsPullback.of_hasPullback p t) ⊤ (isAffineOpen_top _)
  let : _root_.IsReduced Γ(Z, ⊤) := isReduced_of_injective e.symm e.symm.injective
  let : IsReduced Z := isReduced_of_isAffine_isReduced Z
  exact isReduced_of_isOpenImmersion (pullbackLeftPullbackSndIso f j t).inv

set_option maxHeartbeats 1150000 in
-- The excluded coordinates come from the actual singular locus and the specified forbidden points.
/-- A single finite flat projection of a nodal prestable fibre has reduced
positive-degree fibres supported in its smooth locus away from any finite set. -/
theorem exists_actualNodalCurve_finiteFlatProjection_reduced_affineFibres
    [IsAlgClosed K] [IsReduced X] {g : ℕ} (q : X ⟶ Spec (CommRingCat.of K))
    [LocallyOfFinitePresentation q] (P : PrestableFieldFibre q g)
    (T : Set X) (hT : T.Finite) :
    ∃ f : X ⟶ projectiveLine K, f ≫ lineStructureMorphism K = q ∧ IsFinite f ∧ Flat f ∧
      ∃ d : ℕ, 0 < d ∧ ∃ bad : Set K, bad.Finite ∧ ∀ a ∉ bad,
        IsReduced (pullback f (affinePoint K a)) ∧
        (∀ y, (pullback.snd f (affinePoint K a)).finrank y = d) ∧
        Set.range (pullback.fst f (affinePoint K a)) ⊆ (q.smoothLocus : Set X) \ T := by
  let : IsProper q := P.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  obtain ⟨f, hf, hfin, hflat, d, hd, _, hd'⟩ :=
    exists_actualNodalCurve_finiteFlatProjectiveLineMap_positiveDegree q P
  let : IsFinite f := hfin
  let : Flat f := hflat
  obtain ⟨bad, hb, hgood⟩ := actualFiniteFlatProjectiveLine_reduced_affineFibres f
  let c := fun a : K => affinePoint K a (IsLocalRing.closedPoint K)
  let B := (q.smoothLocus : Set X)ᶜ ∪ T
  have hB : B.Finite := (actualNodalCurve_nonSmooth_finite q P.nodal).union hT
  have he : (c ⁻¹' (f '' B)).Finite :=
    Set.Finite.preimage originalAffinePoint_inj.injOn (hB.image f)
  refine ⟨f, hf, hfin, hflat, d, hd, bad ∪ c ⁻¹' (f '' B), hb.union he, fun a ha =>
    ⟨hgood a (fun h => ha (Or.inl h)), hd' _ _, ?_⟩⟩
  rintro _ ⟨z, rfl⟩
  let i := pullback.fst f (affinePoint K a)
  let r := pullback.snd f (affinePoint K a)
  have hr : f (i z) = c a := by
    change (i ≫ f) z = _
    rw [show i ≫ f = r ≫ affinePoint K a from pullback.condition, Scheme.Hom.comp_apply,
      Subsingleton.elim (r z) (IsLocalRing.closedPoint K)]
  have hn : i z ∉ B := fun h => ha (Or.inr ⟨i z, h, hr⟩)
  exact ⟨not_not.mp (fun h => hn (Or.inl h)), fun h => hn (Or.inr h)⟩

end WP.AlgebraicGeometry.MarkedCurves
