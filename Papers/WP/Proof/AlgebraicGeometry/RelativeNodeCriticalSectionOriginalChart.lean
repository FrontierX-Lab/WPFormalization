import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeSectionIdempotentOpen
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeCriticalSectionExpansion
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeEtaleCoordinateDerivations
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeResidueQuadraticCoefficients
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeOriginalEtaleFactorChart
import Mathlib.Tactic.Ring

/-! An actual smooth critical section and split quadratic jet give the original relative étale
node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra AlgebraicGeometry CategoryTheory KaehlerDifferential Module TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry

/-- Around the original point of the actual critical section, the original family has a pointed
relative étale chart in the standard node family. -/
theorem relativeNodeOriginalChart_of_criticalSection_arbitraryBase
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]
    (p : A →ₐ[R] R) (s : Ideal R) [s.IsPrime]
    (w : Fin 2 → A) (b : Basis (Fin 2) A Ω[A⁄R])
    (hw : ∀ i, p (w i) = 0) (hb : ∀ i, b i = KaehlerDifferential.D R A (w i))
    (g : A) (hg : p g ∈ s) (hCrit : ∀ i, p (relativeNodeCoordinateDerivation b i g) = 0)
    (hJet : g - algebraMap R A (p g) - w 0 * w 1 ∈
      s.map (algebraMap R A) ⊔ (s.comap p.toRingHom) ^ 3) :
    ∃ d : A, p d = 1 ∧
      let T := Localization.Away d
      let I : Ideal T := Ideal.span {algebraMap A T g}
      ∃ (Y : Scheme) (y : Y)
        (left : Y ⟶ Spec (CommRingCat.of (T ⧸ I)))
        (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing R (-p g)))),
        Etale left ∧ Etale right ∧
        (left y).asIdeal.comap ((Ideal.Quotient.mk I).comp (algebraMap A T)) = s.comap p.toRingHom ∧
        left ≫ Spec.map (CommRingCat.ofHom (algebraMap R (T ⧸ I))) =
          right ≫ relativeAffineNodeProjection (-p g) := by
  have hFG : (RingHom.ker p.toRingHom).FG :=
    Algebra.FinitePresentation.ker_fG_of_surjective p
      (fun r => ⟨algebraMap R A r, p.commutes r⟩)
  obtain ⟨d, hd, f, hf, hKer⟩ :=
    relativeNodeTranslatedSection_idealOnSectionOpen_of_finiteKernel p hFG w b hw hb
  let T := Localization.Away d
  let wT : Fin 2 → T := fun i => algebraMap A T (w i)
  let bT := relativeNodeBaseChangedCoordinateBasis (T := T) b
  let gT := algebraMap A T g
  let : Smooth R T := Smooth.comp R A T
  have hbT (i : Fin 2) : bT i = KaehlerDifferential.D R T (wT i) :=
    relativeNodeBaseChangedCoordinateBasis_apply b i (w i) (hb i)
  have hKerT : RingHom.ker f.toRingHom = Ideal.span ({wT 0, wT 1} : Set T) := by
    rw [hKer]
    congr 1
    ext x
    simp [eq_comm (a := x), wT, T]
  have hDer (i : Fin 2) (j : Fin 2) :
      f (relativeNodeCoordinateDerivation bT i (wT j)) = if i = j then 1 else 0 := by
    rw [relativeNodeCoordinateDerivation_apply_coordinate bT wT hbT]
    split_ifs <;> simp
  have hCritT (i : Fin 2) : f (relativeNodeCoordinateDerivation bT i gT) = 0 := by
    change f (relativeNodeCoordinateDerivation bT i (algebraMap A T g)) = 0
    rw [relativeNodeBaseChangedCoordinateDerivation_apply, hf]
    exact hCrit i
  obtain ⟨α, β, γ, hExp⟩ := relativeNodeCriticalSection_quadraticExpansion f (wT 0) (wT 1) gT hKerT
    (relativeNodeCoordinateDerivation bT 0) (relativeNodeCoordinateDerivation bT 1)
    (by simpa only [ite_true] using hDer 0 0) (by simpa using hDer 0 1)
    (by simpa using hDer 1 0) (by simpa only [ite_true] using hDer 1 1) (hCritT 0) (hCritT 1)
  let K := s.ResidueField
  let r : T →ₐ[R] K := (Algebra.ofId R K).comp f
  let q := RingHom.ker r.toRingHom
  let : q.IsPrime := RingHom.ker_isPrime r.toRingHom
  have hRF (x : A) : r (algebraMap A T x) = algebraMap R K (p x) := by
    change algebraMap R K (f (algebraMap A T x)) = _
    rw [hf]
  have hq : q.comap (algebraMap A T) = s.comap p.toRingHom := by
    ext x
    change r (algebraMap A T x) = 0 ↔ p x ∈ s
    rw [hRF, ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
  have hz (i : Fin 2) : r (wT i) = 0 := by
    change r (algebraMap A T (w i)) = 0
    rw [hRF, hw, map_zero]
  have hRes (i : Fin 2) : wT i ∈ q := hz i
  have hs : s ≤ RingHom.ker (algebraMap R K) := (Ideal.ker_algebraMap_residueField s).ge
  have hJetT : gT - algebraMap R T (f gT) - wT 0 * wT 1 ∈
      s.map (algebraMap R T) ⊔ q ^ 3 := by
    have hImg := Ideal.mem_map_of_mem (algebraMap A T) hJet
    rw [Ideal.map_sup, Ideal.map_map, ← IsScalarTower.algebraMap_eq R A T, Ideal.map_pow] at hImg
    have hLE : (s.comap p.toRingHom).map (algebraMap A T) ≤ q :=
      Ideal.map_le_iff_le_comap.mpr hq.ge
    apply sup_le_sup le_rfl (Ideal.pow_right_mono hLE 3)
    change algebraMap A T g - algebraMap R T (f (algebraMap A T g)) -
      algebraMap A T (w 0) * algebraMap A T (w 1) ∈ _
    rw [hf, IsScalarTower.algebraMap_apply R A T,
      ← map_mul, ← map_sub, ← map_sub]
    exact hImg
  have hCoeffJet : α * wT 0 ^ 2 + β * (wT 0 * wT 1) + γ * wT 1 ^ 2 - wT 0 * wT 1 ∈
      s.map (algebraMap R T) ⊔ q ^ 3 := by
    have hEq : α * wT 0 ^ 2 + β * (wT 0 * wT 1) + γ * wT 1 ^ 2 - wT 0 * wT 1 =
        gT - algebraMap R T (f gT) - wT 0 * wT 1 := by
      conv_rhs => lhs; lhs; rw [hExp]
      ring
    rw [hEq]
    exact hJetT
  obtain ⟨hα, hβ, hγ⟩ := relativeNodeResidueSplitJet_coefficients wT r hz s hs α β γ hCoeffJet
    (by
      let : Algebra (MvPolynomial (Fin 2) R) T := (MvPolynomial.aeval wT).toRingHom.toAlgebra
      let : FormallyEtale (MvPolynomial (Fin 2) R) T :=
        relativeNodeFormallyEtaleCoordinates_of_basis wT bT hbT
      infer_instance)
  have hβu : β ∉ q := fun h => one_ne_zero (hβ.symm.trans (show r β = 0 from h))
  have hTq : gT ∈ q := by
    change r (algebraMap A T g) = 0
    rw [hRF, ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
    exact hg
  have hExpT : gT = α * wT 0 ^ 2 + β * wT 0 * wT 1 + γ * wT 1 ^ 2 - algebraMap R T (-p g) := by
    rw [hExp, map_neg, sub_neg_eq_add, show f gT = p g from hf g]
    ring
  obtain ⟨Y, y, left, right, hL, hR, hPoint, hGround⟩ :=
    relativeNodeOriginalEtaleFactorChart q bT (wT 0) (wT 1) α β γ gT (-p g)
      (hRes 0) (hRes 1) hα hβu hγ (hbT 0) (hbT 1) hExpT hTq
  refine ⟨d, hd, Y, y, left, right, hL, hR, ?_, hGround⟩
  rw [← Ideal.comap_comap, hPoint, hq]

/-- The original critical-section diagram over a Noetherian ambient. -/
theorem relativeNodeOriginalChart_of_criticalSection
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A] [IsNoetherianRing A]
    (p : A →ₐ[R] R) (s : Ideal R) [s.IsPrime]
    (w : Fin 2 → A) (b : Basis (Fin 2) A Ω[A⁄R])
    (hw : ∀ i, p (w i) = 0) (hb : ∀ i, b i = KaehlerDifferential.D R A (w i))
    (g : A) (hg : p g ∈ s) (hCrit : ∀ i, p (relativeNodeCoordinateDerivation b i g) = 0)
    (hJet : g - algebraMap R A (p g) - w 0 * w 1 ∈
      s.map (algebraMap R A) ⊔ (s.comap p.toRingHom) ^ 3) :
    ∃ d : A, p d = 1 ∧
      let T := Localization.Away d
      let I : Ideal T := Ideal.span {algebraMap A T g}
      ∃ (Y : Scheme) (y : Y)
        (left : Y ⟶ Spec (CommRingCat.of (T ⧸ I)))
        (right : Y ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing R (-p g)))),
        Etale left ∧ Etale right ∧
        (left y).asIdeal.comap ((Ideal.Quotient.mk I).comp (algebraMap A T)) = s.comap p.toRingHom ∧
        left ≫ Spec.map (CommRingCat.ofHom (algebraMap R (T ⧸ I))) =
          right ≫ relativeAffineNodeProjection (-p g) :=
  relativeNodeOriginalChart_of_criticalSection_arbitraryBase p s w b hw hb g hg hCrit hJet

end WP.AlgebraicGeometry
