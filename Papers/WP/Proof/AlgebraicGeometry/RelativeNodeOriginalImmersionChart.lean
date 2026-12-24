import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeAmbientImmersionEquation
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeOriginalSplitFibreChart
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodePrincipalAmbientQuotient
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeSmoothAmbient

/-! The genuine affine nodal immersion gives an étale diagram of the actual original affine
family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra AlgebraicGeometry CategoryTheory KaehlerDifferential
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry

set_option maxHeartbeats 700000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- At the original affine fibre point, the actual flat ambient immersion has an étale split
node diagram over an étale neighbourhood of the original base. -/
theorem relativeNodeOriginalEtaleChart_of_affineImmersion_of_finiteKernel
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Module.Flat R B]
    [Algebra (MvPolynomial (Fin 2) R) A] [IsScalarTower R (MvPolynomial (Fin 2) R) A]
    [Algebra.Etale (MvPolynomial (Fin 2) R) A]
    (φ : A →ₐ[R] B) (surj : Function.Surjective φ)
    (hFG : (RingHom.ker φ.toRingHom).FG)
    (m : Ideal R) (q : PrimeSpectrum B) (hq : m.map (algebraMap R B) ≤ q.asIdeal) :
    let K := R ⧸ m
    let P := MvPolynomial (Fin 2) R
    let N := RelativeNodeBinaryFibreRing K
    let J := m.map (algebraMap R B)
    ∀ (b : N →ₐ[K] (B ⧸ J)), b.toRingHom.FormallyEtale →
      (∀ i : Fin 2, Ideal.Quotient.mk J (φ (algebraMap P A (MvPolynomial.X i))) =
        b (Ideal.Quotient.mk _ (MvPolynomial.X i))) →
      (∀ i : Fin 2, φ (algebraMap P A (MvPolynomial.X i)) ∈ q.asIdeal) →
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (h : C) (Y : Scheme) (y : Y)
        (left : Y ⟶ Spec (CommRingCat.of B))
        (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing C h))),
        Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) ∧ Etale left ∧ Etale right ∧
          left y = q ∧ left ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
            right ≫ relativeAffineNodeProjection h ≫
              Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
  intro K P N J b hb hCoord hPoint
  let : Algebra.Smooth R A := relativeNodeSmoothAmbient_smooth R A
  obtain ⟨d, hd, g, hg, hResidue⟩ :=
    relativeNodeAmbientImmersion_hasSplitFibreEquation_of_finiteKernel φ surj hFG m q.asIdeal
      hq b hb hCoord
  let T := Localization.Away d
  let U := Localization.Away (φ d)
  let F := Localization.awayMapₐ φ d
  let Q := T ⧸ Ideal.span {g}
  let e := relativeNodePrincipalAmbientQuotientEquiv φ surj d g hg
  obtain ⟨z, hz⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap B U)) := by
    rw [PrimeSpectrum.localization_away_comap_range U (φ d)]
    exact hd
  let p := z.asIdeal.comap F.toRingHom
  let : p.IsPrime := Ideal.comap_isPrime _ _
  have hMap (a : A) : algebraMap A T a ∈ p ↔ φ a ∈ q.asIdeal := by
    change F (algebraMap A T a) ∈ z.asIdeal ↔ _
    rw [relativeNodeAmbientAwayHom_map]
    exact SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal hz) _
  have hp : m.map (algebraMap R T) ≤ p := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change algebraMap R T r ∈ p
    rw [IsScalarTower.algebraMap_apply R A T, hMap, φ.commutes]
    exact hq (Ideal.mem_map_of_mem _ hr)
  have hgp : g ∈ p := by
    change F g ∈ z.asIdeal
    have hKer : RingHom.ker F.toRingHom = Ideal.span {g} :=
      (relativeNodeAmbientAwayHom_ker φ d).trans hg
    have hm : g ∈ RingHom.ker F.toRingHom := hKer.symm ▸ Ideal.subset_span (Set.mem_singleton g)
    rw [show F g = 0 from RingHom.mem_ker.mp hm]
    exact z.asIdeal.zero_mem
  let : Algebra.Etale P T := Algebra.Etale.comp P A T
  let : Algebra.Smooth R T := relativeNodeSmoothAmbient_smooth R T
  let w : Fin 2 → T := fun i => algebraMap P T (MvPolynomial.X i)
  have hw (i : Fin 2) : w i ∈ p := by
    change algebraMap P T (MvPolynomial.X i) ∈ p
    rw [IsScalarTower.algebraMap_apply P A T, hMap]
    exact hPoint i
  have hgFibre : g - w 0 * w 1 ∈ m.map (algebraMap R T) := by
    change g - algebraMap P T (MvPolynomial.X 0) * algebraMap P T (MvPolynomial.X 1) ∈ _
    rw [IsScalarTower.algebraMap_apply P A T, IsScalarTower.algebraMap_apply P A T, ← map_mul]
    exact hResidue
  obtain ⟨C, cRing, cAlg, h, Y, y, left₀, right, hc, hl, hr, hy, hGround⟩ :=
    relativeNodeOriginalEtaleChart_of_splitFibreEquation_arbitraryBase m p hp
      (relativeNodeSmoothAmbientBasis R T) w (relativeNodeSmoothAmbientBasis_apply R T)
      (hw 0) (hw 1) g hgp hgFibre
  let toWindow : Spec (CommRingCat.of Q) ⟶ Spec (CommRingCat.of U) :=
    Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  let inclusion : Spec (CommRingCat.of U) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B U))
  let : IsIso toWindow := isIso_SpecMap_iff.mpr e.symm.bijective
  let : IsOpenImmersion inclusion := IsOpenImmersion.of_isLocalization (φ d)
  let : Etale left₀ := hl
  let left := left₀ ≫ toWindow ≫ inclusion
  refine ⟨C, cRing, cAlg, h, Y, y, left, right, hc,
    inferInstanceAs (Etale (left₀ ≫ toWindow ≫ inclusion)), hr, ?_, ?_⟩
  · have hWindow : toWindow (left₀ y) = z := by
      apply PrimeSpectrum.ext
      ext a
      obtain ⟨t, rfl⟩ := relativeNodeAmbientAwayHom_surjective φ surj d a
      change e.symm (F t) ∈ (left₀ y).asIdeal ↔ F t ∈ z.asIdeal
      rw [show e.symm (F t) = Ideal.Quotient.mk (Ideal.span {g}) t from
        e.symm_apply_eq.mpr (relativeNodePrincipalAmbientQuotientEquiv_mk φ surj d g hg t).symm]
      exact SetLike.ext_iff.mp hy t
    change inclusion (toWindow (left₀ y)) = q
    rw [hWindow]
    exact hz
  · have hBase : toWindow ≫ inclusion ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
        Spec.map (CommRingCat.ofHom (algebraMap R Q)) := by
      unfold toWindow inclusion
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      ext r
      change e.symm (algebraMap B U (algebraMap R B r)) = algebraMap R Q r
      rw [← IsScalarTower.algebraMap_apply R B U, e.symm.commutes]
    change (left₀ ≫ toWindow ≫ inclusion) ≫ _ = _
    simp only [Category.assoc]
    rw [hBase, hGround]

set_option maxHeartbeats 700000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The same original diagram over a Noetherian base. -/
theorem relativeNodeOriginalEtaleChart_of_affineImmersion
    {R A B : Type} [CommRing R] [IsNoetherianRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Module.Flat R B]
    [Algebra (MvPolynomial (Fin 2) R) A] [IsScalarTower R (MvPolynomial (Fin 2) R) A]
    [Algebra.Etale (MvPolynomial (Fin 2) R) A]
    (φ : A →ₐ[R] B) (surj : Function.Surjective φ)
    (m : Ideal R) (q : PrimeSpectrum B) (hq : m.map (algebraMap R B) ≤ q.asIdeal) :
    let K := R ⧸ m
    let P := MvPolynomial (Fin 2) R
    let N := RelativeNodeBinaryFibreRing K
    let J := m.map (algebraMap R B)
    ∀ (b : N →ₐ[K] (B ⧸ J)), b.toRingHom.FormallyEtale →
      (∀ i : Fin 2, Ideal.Quotient.mk J (φ (algebraMap P A (MvPolynomial.X i))) =
        b (Ideal.Quotient.mk _ (MvPolynomial.X i))) →
      (∀ i : Fin 2, φ (algebraMap P A (MvPolynomial.X i)) ∈ q.asIdeal) →
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (h : C) (Y : Scheme) (y : Y)
        (left : Y ⟶ Spec (CommRingCat.of B))
        (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing C h))),
        Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) ∧ Etale left ∧ Etale right ∧
          left y = q ∧ left ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
            right ≫ relativeAffineNodeProjection h ≫ Spec.map (CommRingCat.ofHom (algebraMap R
              C)) :=
  relativeNodeOriginalEtaleChart_of_affineImmersion_of_finiteKernel φ surj
    (by
      let : Algebra.Smooth R A := relativeNodeSmoothAmbient_smooth R A
      let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
      exact IsNoetherian.noetherian _) m q hq

end WP.AlgebraicGeometry
