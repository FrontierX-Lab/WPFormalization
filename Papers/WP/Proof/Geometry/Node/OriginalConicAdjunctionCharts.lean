import Papers.WP.Proof.Geometry.Node.RegularHypersurfaceNativeExt
import Papers.WP.Proof.Geometry.Node.OriginalMarkedQuadraticTransitions
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.RingTheory.Extension.Cotangent.Basic

/-! Genuine ambient differentials and principal Ext objects of the original conic charts. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ConicNativeExt
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HypersurfaceExt OriginalMarkedCartier
open scoped TensorProduct WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveZeroFiber

universe u

abbrev pairIndex := Set.powersetCard (Fin 2) 2

def fullPair : pairIndex := ⟨Finset.univ, by simp [Set.powersetCard]⟩

instance pairIndex_subsingleton : Subsingleton pairIndex where
  allEq s t := by
    apply Subtype.ext
    have hs : s.val = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by simp)
    have ht : t.val = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by simp)
    exact hs.trans ht.symm

variable (R : Type u) [CommRing R]

abbrev ambientRing := MvPolynomial (Fin 2) R
abbrev topDifferentials := ⋀[ambientRing R]^2 Ω[ambientRing R⁄R]

/-- This is the actual top exterior power of the native Kähler module. -/
def topDifferentialEquiv : topDifferentials R ≃ₗ[ambientRing R] ambientRing R :=
  ((KaehlerDifferential.mvPolynomialBasis R (Fin 2)).exteriorPower 2).repr.trans
    (Finsupp.uniqueLinearEquiv (ambientRing R) (ambientRing R) fullPair)

def volume : topDifferentials R := (topDifferentialEquiv R).symm 1

@[simp] theorem topDifferentialEquiv_volume : topDifferentialEquiv R (volume R) = 1 :=
  (topDifferentialEquiv R).apply_symm_apply 1

theorem volume_generates (n : topDifferentials R) :
    n = topDifferentialEquiv R n • volume R := by
  apply (topDifferentialEquiv R).injective
  rw [LinearEquiv.map_smul, topDifferentialEquiv_volume, smul_eq_mul, mul_one]

theorem fullPair_embedding :
    (Set.powersetCard.ofFinEmbEquiv.symm fullPair : Fin 2 → Fin 2) = id := by
  let e := Set.powersetCard.ofFinEmbEquiv.symm fullPair
  have h : e (0 : Fin 2) < e 1 := e.strictMono (by decide)
  have h₀ := (e (0 : Fin 2)).isLt
  have h₁ := (e (1 : Fin 2)).isLt
  funext i
  change e i = i
  apply Fin.ext
  fin_cases i
  · change (e 0).val = 0
    omega
  · change (e 1).val = 1
    omega

/-- The generator is precisely dX₀∧dX₁ in the original coordinate order. -/
theorem volume_eq_ordered_wedge :
    volume R = exteriorPower.ιMulti (ambientRing R) 2
      (fun i : Fin 2 => KaehlerDifferential.D R (ambientRing R) (MvPolynomial.X i)) := by
  have he : ((KaehlerDifferential.mvPolynomialBasis R (Fin 2)).exteriorPower 2) fullPair =
      exteriorPower.ιMulti (ambientRing R) 2
        (fun i : Fin 2 => KaehlerDifferential.D R (ambientRing R) (MvPolynomial.X i)) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, fullPair_embedding]
    congr 1
    ext i
    exact KaehlerDifferential.mvPolynomialBasis_apply R (Fin 2) i
  apply (topDifferentialEquiv R).injective
  rw [← he, topDifferentialEquiv_volume]
  simp [topDifferentialEquiv]

/-- Variable 0 is the moving affine coordinate; variable 1 is the chart parameter. -/
def bivariateEquiv : ambientRing R ≃ₐ[R] Polynomial (Polynomial R) :=
  (MvPolynomial.finSuccEquiv R 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv R (Fin 1)))

@[simp] theorem bivariateEquiv_X_zero :
    bivariateEquiv R (MvPolynomial.X 0) = Polynomial.X := by
  simp [bivariateEquiv, MvPolynomial.finSuccEquiv_X_zero]

@[simp] theorem bivariateEquiv_X_one :
    bivariateEquiv R (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv R (Fin 1)))
    (MvPolynomial.finSuccEquiv R 1 (MvPolynomial.X (0 : Fin 1).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ]
  simp [MvPolynomial.uniqueAlgEquiv]

@[simp] theorem bivariateEquiv_C (r : R) :
    bivariateEquiv R (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) :=
  (bivariateEquiv R).commutes r

def infinityEquation (t : R) : ambientRing R :=
  MvPolynomial.X 0 - MvPolynomial.C t * MvPolynomial.X 1 ^ 2

def zEquation (t : R) : ambientRing R :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t

theorem bivariateEquiv_infinityEquation (t : R) :
    bivariateEquiv R (infinityEquation R t) =
      Polynomial.X - Polynomial.C (Polynomial.C t * Polynomial.X ^ 2) := by
  simp only [infinityEquation, map_sub, map_mul, map_pow, bivariateEquiv_X_zero,
    bivariateEquiv_X_one, bivariateEquiv_C]

theorem bivariateEquiv_zEquation (t : R) :
    bivariateEquiv R (zEquation R t) =
      Polynomial.C Polynomial.X * Polynomial.X - Polynomial.C (Polynomial.C t) := by
  simp only [zEquation, map_sub, map_mul, bivariateEquiv_X_zero,
    bivariateEquiv_X_one, bivariateEquiv_C]
  ring

theorem infinityEquation_regular (t : R) : IsRegular (infinityEquation R t) := by
  apply regular_of_injective (bivariateEquiv R).toRingHom (bivariateEquiv R).injective
  change IsRegular (bivariateEquiv R (infinityEquation R t))
  rw [bivariateEquiv_infinityEquation]
  exact (Polynomial.monic_X_sub_C _).isRegular

theorem zEquation_regular (t : R) : IsRegular (zEquation R t) := by
  apply regular_of_injective (bivariateEquiv R).toRingHom (bivariateEquiv R).injective
  change IsRegular (bivariateEquiv R (zEquation R t))
  rw [bivariateEquiv_zEquation]
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _⟩
  · apply isRegular_iff_mem_nonZeroDivisors.mpr
    apply Polynomial.mem_nonZeroDivisors_of_leadingCoeff
    rw [Polynomial.leadingCoeff_sub_of_degree_lt
      (Polynomial.degree_C_lt_degree_C_mul_X (Polynomial.X_ne_zero)),
      Polynomial.leadingCoeff_C_mul_X]
    exact Polynomial.isRegular_X.mem_nonZeroDivisors

/-- This is the stock conormal presentation of the actual affine quotient. -/
def chartPresentation (f : ambientRing R) : Algebra.Extension R (quotientRing (ambientRing R) f) :=
  Algebra.Extension.ofSurjective (Ideal.Quotient.mkₐ R (relationIdeal (ambientRing R) f))
    (Ideal.Quotient.mk_surjective)

def relationClass (f : ambientRing R) : (chartPresentation R f).Cotangent :=
  Algebra.Extension.Cotangent.mk ⟨f, by
    change Ideal.Quotient.mk (relationIdeal (ambientRing R) f) f = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))⟩

/-- The original conormal class maps to the genuine universal differential of f. -/
theorem relationClass_differential (f : ambientRing R) :
    (chartPresentation R f).cotangentComplex (relationClass R f) =
      (1 : quotientRing (ambientRing R) f) ⊗ₜ[ambientRing R]
        KaehlerDifferential.D R (ambientRing R) f := rfl

/-- The original polynomial chart is the literal quotient, with its R-algebra structure. -/
def infinityQuotientEquiv (t : R) :
    quotientRing (ambientRing R) (infinityEquation R t) ≃ₐ[R] Polynomial R :=
  (Ideal.quotientEquivAlg _ _ (bivariateEquiv R) (by
    rw [relationIdeal, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun a => Ideal.span {a}) (bivariateEquiv_infinityEquation R t).symm)).trans
      ((Polynomial.quotientSpanXSubCAlgEquiv (Polynomial.C t * Polynomial.X ^ 2)).restrictScalars R)

@[simp] theorem infinityQuotientEquiv_X_zero (t : R) :
    infinityQuotientEquiv R t
        (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = Polynomial.C t * Polynomial.X ^ 2 := by
  simp [infinityQuotientEquiv]

@[simp] theorem infinityQuotientEquiv_X_one (t : R) :
    infinityQuotientEquiv R t (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = Polynomial.X := by
  simp [infinityQuotientEquiv]

/-- The underlying group is always the genuine stock derived Ext. -/
abbrev chartExt (f : ambientRing R) :=
  nativeExtOne (ambientRing R) f (topDifferentials R)

/-- Its free frame is proved by the actual resolution and the genuine ambient volume form. -/
def chartExtFrame (f : ambientRing R) (hf : IsRegular f) :
    quotientRing (ambientRing R) f ≃ₗ[ambientRing R] chartExt R f :=
  nativeUnitEquiv (ambientRing R) f hf ≪≫ₗ
    nativeCoefficientEquiv (ambientRing R) f (ambientRing R) (topDifferentials R)
      hf (topDifferentialEquiv R).symm

@[simp] theorem chartExtFrame_mk (f : ambientRing R) (hf : IsRegular f)
    (p : ambientRing R) :
    chartExtFrame R f hf (Ideal.Quotient.mk _ p) =
      connecting (ambientRing R) f (topDifferentials R) hf (p • volume R) := by
  rw [chartExtFrame, LinearEquiv.trans_apply, nativeUnitEquiv_mk,
    nativeCoefficientEquiv_connecting]
  congr 1
  simpa only [volume, smul_eq_mul, mul_one] using
    (topDifferentialEquiv R).symm.map_smul p (1 : ambientRing R)

/-- The actual affine quotient acts on the native Ext frame by its proved torsion action. -/
def chartExtFrameOverQuotient (f : ambientRing R) (hf : IsRegular f) :
    let _ := nativeQuotientModule (ambientRing R) f (topDifferentials R) hf
    quotientRing (ambientRing R) f ≃ₗ[quotientRing (ambientRing R) f] chartExt R f := by
  letI := nativeQuotientModule (ambientRing R) f (topDifferentials R) hf
  refine { (chartExtFrame R f hf).toAddEquiv with map_smul' := ?_ }
  intro a x
  refine Quotient.inductionOn' a ?_
  intro p
  change chartExtFrame R f hf (p • x) = p • chartExtFrame R f hf x
  exact (chartExtFrame R f hf).map_smul p x

section NativeCoefficientBaseChange
variable (f : ambientRing R) (S : Type u) [CommRing S] (φ : R →+* S)

/-- Actual base change of the regular two-term resolution with its ordered native volume.
This is a proved computation of stock Ext, not a general nonflat Ext base-change assertion. -/
def chartExtResolutionBaseChange (hf : IsRegular f)
    (hg : IsRegular (MvPolynomial.map φ f)) :
    let _ := (scalarQuotientMap (ambientRing R) f (ambientRing S) (MvPolynomial.map φ)).toAlgebra
    let _ := nativeQuotientModule (ambientRing R) f (topDifferentials R) hf
    let _ := nativeQuotientModule (ambientRing S) (MvPolynomial.map φ f) (topDifferentials S) hg
    (quotientRing (ambientRing S) (MvPolynomial.map φ f) ⊗[quotientRing (ambientRing R) f]
      chartExt R f) ≃ₗ[quotientRing (ambientRing S) (MvPolynomial.map φ f)]
        chartExt S (MvPolynomial.map φ f) := by
  letI := (scalarQuotientMap (ambientRing R) f (ambientRing S) (MvPolynomial.map φ)).toAlgebra
  letI := nativeQuotientModule (ambientRing R) f (topDifferentials R) hf
  letI := nativeQuotientModule (ambientRing S) (MvPolynomial.map φ f) (topDifferentials S) hg
  exact (TensorProduct.AlgebraTensorModule.congr
    (LinearEquiv.refl (quotientRing (ambientRing S) (MvPolynomial.map φ f)) _)
    (chartExtFrameOverQuotient R f hf).symm) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid (quotientRing (ambientRing R) f)
      (quotientRing (ambientRing S) (MvPolynomial.map φ f))
      (quotientRing (ambientRing S) (MvPolynomial.map φ f)) ≪≫ₗ
    chartExtFrameOverQuotient S (MvPolynomial.map φ f) hg

/-- The normalization uses the two actual connecting classes and universal ordered volumes. -/
theorem chartExtResolutionBaseChange_connecting (hf : IsRegular f)
    (hg : IsRegular (MvPolynomial.map φ f)) (p : ambientRing R) :
    let _ := (scalarQuotientMap (ambientRing R) f (ambientRing S) (MvPolynomial.map φ)).toAlgebra
    let _ := nativeQuotientModule (ambientRing R) f (topDifferentials R) hf
    let _ := nativeQuotientModule (ambientRing S) (MvPolynomial.map φ f) (topDifferentials S) hg
    chartExtResolutionBaseChange R f S φ hf hg
      (1 ⊗ₜ connecting (ambientRing R) f (topDifferentials R) hf (p • volume R)) =
      connecting (ambientRing S) (MvPolynomial.map φ f) (topDifferentials S) hg
        (MvPolynomial.map φ p • volume S) := by
  let _ := (scalarQuotientMap (ambientRing R) f (ambientRing S) (MvPolynomial.map φ)).toAlgebra
  let _ := nativeQuotientModule (ambientRing R) f (topDifferentials R) hf
  let _ := nativeQuotientModule (ambientRing S) (MvPolynomial.map φ f) (topDifferentials S) hg
  change (chartExtFrameOverQuotient S (MvPolynomial.map φ f) hg)
    (TensorProduct.AlgebraTensorModule.rid (quotientRing (ambientRing R) f)
      (quotientRing (ambientRing S) (MvPolynomial.map φ f))
      (quotientRing (ambientRing S) (MvPolynomial.map φ f))
        ((TensorProduct.AlgebraTensorModule.congr
          (LinearEquiv.refl (quotientRing (ambientRing S) (MvPolynomial.map φ f)) _)
          (chartExtFrameOverQuotient R f hf).symm)
            (1 ⊗ₜ connecting (ambientRing R) f (topDifferentials R) hf (p • volume R)))) = _
  rw [TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  have h : (chartExtFrameOverQuotient R f hf).symm
      (connecting (ambientRing R) f (topDifferentials R) hf (p • volume R)) =
        Ideal.Quotient.mk (relationIdeal (ambientRing R) f) p :=
    (chartExtFrameOverQuotient R f hf).symm_apply_eq.mpr (chartExtFrame_mk R f hf p).symm
  rw [h, TensorProduct.AlgebraTensorModule.rid_tmul]
  change chartExtFrame S (MvPolynomial.map φ f) hg
    (scalarQuotientMap (ambientRing R) f (ambientRing S) (MvPolynomial.map φ)
      (Ideal.Quotient.mk _ p) * 1) = _
  rw [mul_one, scalarQuotientMap_mk, chartExtFrame_mk]

end NativeCoefficientBaseChange

abbrev infinityExt (t : R) := chartExt R (infinityEquation R t)
abbrev zExt (t : R) := chartExt R (zEquation R t)

def infinityExtGenerator (t : R) : infinityExt R t :=
  connecting (ambientRing R) (infinityEquation R t) (topDifferentials R)
    (infinityEquation_regular R t) (volume R)

def zExtGenerator (t : R) : zExt R t :=
  connecting (ambientRing R) (zEquation R t) (topDifferentials R)
    (zEquation_regular R t) (volume R)

/-- Scalar specialization retains the original equation, with no flatness premise. -/
theorem infinityEquation_map {S : Type u} [CommRing S] (ρ : R →+* S) (t : R) :
    MvPolynomial.map ρ (infinityEquation R t) = infinityEquation S (ρ t) := by
  simp [infinityEquation]

theorem zEquation_map {S : Type u} [CommRing S] (ρ : R →+* S) (t : R) :
    MvPolynomial.map ρ (zEquation R t) = zEquation S (ρ t) := by
  simp [zEquation]

/-- This is regularity of each actual new equation, not preservation for arbitrary base change. -/
theorem specialized_equations_regular {S : Type u} [CommRing S] (ρ : R →+* S) (t : R) :
    IsRegular (MvPolynomial.map ρ (infinityEquation R t)) ∧
      IsRegular (MvPolynomial.map ρ (zEquation R t)) := by
  rw [infinityEquation_map, zEquation_map]
  exact ⟨infinityEquation_regular S (ρ t), zEquation_regular S (ρ t)⟩

/-- The ordered original Z coordinates are x=X/Z, y=Y/Z. -/
def zBivariateEquiv : ambientRing R ≃ₐ[R] Polynomial (Polynomial R) :=
  (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).trans (bivariateEquiv R)

@[simp] theorem zBivariateEquiv_X_zero :
    zBivariateEquiv R (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [zBivariateEquiv, MvPolynomial.renameEquiv_apply]

@[simp] theorem zBivariateEquiv_X_one :
    zBivariateEquiv R (MvPolynomial.X 1) = Polynomial.X := by
  simp [zBivariateEquiv, MvPolynomial.renameEquiv_apply]

@[simp] theorem zBivariateEquiv_C (a : R) :
    zBivariateEquiv R (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) :=
  (zBivariateEquiv R).commutes a

theorem zBivariateEquiv_equation (t : R) :
    zBivariateEquiv R (zEquation R t) =
      Polynomial.C Polynomial.X * Polynomial.X - Polynomial.C (Polynomial.C t) := by
  simp only [zEquation, map_sub, map_mul, zBivariateEquiv_X_zero,
    zBivariateEquiv_X_one, zBivariateEquiv_C]

section FieldZ
variable (L : Type u) [Field L]

/-- The target is the independently existing affine ring of the literal field fibre. -/
def zFieldQuotientEquiv (c : L) :
    quotientRing (ambientRing L) (zEquation L c) ≃ₐ[L] Hyperbola.CoordinateRing L c :=
  Ideal.quotientEquivAlg _ _ (zBivariateEquiv L) (by
    rw [relationIdeal, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun a => Ideal.span {a}) (zBivariateEquiv_equation L c).symm)

@[simp] theorem zFieldQuotientEquiv_X_zero (c : L) :
    zFieldQuotientEquiv L c (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
      Ideal.Quotient.mk (Hyperbola.equationIdeal L c) (NodeAlgebra.innerX L) := by
  simp [zFieldQuotientEquiv, NodeAlgebra.innerX]

@[simp] theorem zFieldQuotientEquiv_X_one (c : L) :
    zFieldQuotientEquiv L c (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
      Ideal.Quotient.mk (Hyperbola.equationIdeal L c) (NodeAlgebra.outerY L) := by
  simp [zFieldQuotientEquiv, NodeAlgebra.outerY]

end FieldZ

section OriginalZ
variable (K : Type u) [Field K]

/-- The original T action on the localized Z chart, not the inner-X coefficient action. -/
def zGround : markedBaseRing K →+* markedZRing K :=
  IsLocalization.Away.lift (Polynomial.X - 1 : Polynomial K)
    (g := (algebraMap (Polynomial (Polynomial K)) (markedZRing K)).comp
      (NodeSmoothing.parameterMap K).toRingHom) (by
      rw [RingHom.comp_apply, map_sub, map_one]
      exact IsLocalization.Away.algebraMap_isUnit (S := markedZRing K)
        (NodeSmoothing.parameterMap K Polynomial.X - 1))

@[simp] theorem zGround_algebraMap (p : Polynomial K) :
    zGround K (algebraMap (Polynomial K) (markedBaseRing K) p) =
      algebraMap (Polynomial (Polynomial K)) (markedZRing K)
        (NodeSmoothing.parameterMap K p) := IsLocalization.Away.lift_eq _ _ p

def zCoordinate (i : Fin 2) : markedZRing K :=
  ![algebraMap (Polynomial (Polynomial K)) (markedZRing K) (NodeAlgebra.innerX K),
    algebraMap (Polynomial (Polynomial K)) (markedZRing K) (NodeAlgebra.outerY K)] i

theorem zGround_parameter : zGround K (markedParameter K) =
    zCoordinate K 0 * zCoordinate K 1 := by
  rw [markedParameter, zGround_algebraMap]
  change algebraMap (Polynomial (Polynomial K)) (markedZRing K)
      (NodeSmoothing.parameterMap K Polynomial.X) =
    algebraMap (Polynomial (Polynomial K)) (markedZRing K) (NodeAlgebra.innerX K) *
      algebraMap (Polynomial (Polynomial K)) (markedZRing K) (NodeAlgebra.outerY K)
  exact (congrArg (algebraMap (Polynomial (Polynomial K)) (markedZRing K))
    (NodeSmoothing.parameterMap_X K)).trans (map_mul _ _ _)

abbrev baseAmbient := ambientRing (markedBaseRing K)
abbrev baseZQuotient := quotientRing (baseAmbient K)
  (zEquation (markedBaseRing K) (markedParameter K))

def zAmbientMap : baseAmbient K →+* markedZRing K :=
  MvPolynomial.eval₂Hom (zGround K) (zCoordinate K)

@[simp] theorem zAmbientMap_C (a : markedBaseRing K) :
    zAmbientMap K (MvPolynomial.C a) = zGround K a := MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem zAmbientMap_X (i : Fin 2) :
    zAmbientMap K (MvPolynomial.X i) = zCoordinate K i :=
  MvPolynomial.eval₂Hom_X' (zGround K) (zCoordinate K) i

def zQuotientToOriginal : baseZQuotient K →+* markedZRing K :=
  Ideal.Quotient.lift _ (zAmbientMap K) (by
    change relationIdeal _ _ ≤ RingHom.ker (zAmbientMap K)
    apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    change zAmbientMap K (zEquation (markedBaseRing K) (markedParameter K)) = 0
    rw [zEquation, map_sub, map_mul, zAmbientMap_C,
      zAmbientMap_X, zAmbientMap_X, zGround_parameter, sub_self])

@[simp] theorem zQuotientToOriginal_mk (p : baseAmbient K) :
    zQuotientToOriginal K (Ideal.Quotient.mk _ p) = zAmbientMap K p := rfl

def quotientZCoordinate (i : Fin 2) : baseZQuotient K :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

def quotientZGround : markedBaseRing K →+* baseZQuotient K :=
  (Ideal.Quotient.mk _).comp MvPolynomial.C

theorem quotientZ_relation : quotientZCoordinate K 0 * quotientZCoordinate K 1 =
    quotientZGround K (markedParameter K) := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk _ (zEquation (markedBaseRing K) (markedParameter K)) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- Original affine K[X,Y] maps into the literal relative hypersurface quotient. -/
def originalZPolynomialMap : Polynomial (Polynomial K) →+* baseZQuotient K :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      ((quotientZGround K).comp (algebraMap K (markedBaseRing K)))
      (quotientZCoordinate K 0)) (quotientZCoordinate K 1)

@[simp] theorem originalZPolynomialMap_inner :
    originalZPolynomialMap K (NodeAlgebra.innerX K) = quotientZCoordinate K 0 := by
  simp [originalZPolynomialMap, NodeAlgebra.innerX]

@[simp] theorem originalZPolynomialMap_outer :
    originalZPolynomialMap K (NodeAlgebra.outerY K) = quotientZCoordinate K 1 := by
  simp [originalZPolynomialMap, NodeAlgebra.outerY]

@[simp] theorem originalZPolynomialMap_C_C (a : K) :
    originalZPolynomialMap K (Polynomial.C (Polynomial.C a)) =
      quotientZGround K (algebraMap K (markedBaseRing K) a) := by
  simp [originalZPolynomialMap]

theorem originalZPolynomialMap_parameter (p : Polynomial K) :
    originalZPolynomialMap K (NodeSmoothing.parameterMap K p) =
      quotientZGround K (algebraMap (Polynomial K) (markedBaseRing K) p) := by
  have h : (originalZPolynomialMap K).comp (NodeSmoothing.parameterMap K).toRingHom =
      (quotientZGround K).comp (algebraMap (Polynomial K) (markedBaseRing K)) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      change originalZPolynomialMap K (NodeSmoothing.parameterMap K (Polynomial.C a)) =
        quotientZGround K (algebraMap (Polynomial K) (markedBaseRing K) (Polynomial.C a))
      rw [show NodeSmoothing.parameterMap K (Polynomial.C a) =
        Polynomial.C (Polynomial.C a) from (NodeSmoothing.parameterMap K).commutes a,
        originalZPolynomialMap_C_C]
      exact congrArg (quotientZGround K)
        (IsScalarTower.algebraMap_apply K (Polynomial K) (markedBaseRing K) a)
    · change originalZPolynomialMap K (NodeSmoothing.parameterMap K Polynomial.X) = _
      rw [NodeSmoothing.parameterMap_X, map_mul, originalZPolynomialMap_inner,
        originalZPolynomialMap_outer, quotientZ_relation]
      rfl
  exact DFunLike.congr_fun h p

/-- The denominator T-1 is genuinely invertible in the hypersurface quotient. -/
def originalZToQuotient : markedZRing K →+* baseZQuotient K :=
  IsLocalization.Away.lift (NodeSmoothing.parameterMap K Polynomial.X - 1)
    (g := originalZPolynomialMap K) (by
      rw [map_sub, map_one, originalZPolynomialMap_parameter]
      change IsUnit (quotientZGround K (markedParameter K) - 1)
      rw [← map_one (quotientZGround K), ← map_sub]
      exact (markedParameter_sub_one_unit K).map (quotientZGround K))

@[simp] theorem originalZToQuotient_algebraMap (p : Polynomial (Polynomial K)) :
    originalZToQuotient K (algebraMap _ (markedZRing K) p) = originalZPolynomialMap K p :=
  IsLocalization.Away.lift_eq _ _ p

theorem originalZToQuotient_zGround (a : markedBaseRing K) :
    originalZToQuotient K (zGround K a) = quotientZGround K a := by
  have h : (originalZToQuotient K).comp (zGround K) = quotientZGround K := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X - 1 : Polynomial K))
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, zGround_algebraMap, originalZToQuotient_algebraMap,
      originalZPolynomialMap_parameter]
  exact DFunLike.congr_fun h a

@[simp] theorem zQuotientToOriginal_ground (a : markedBaseRing K) :
    zQuotientToOriginal K (quotientZGround K a) = zGround K a := zAmbientMap_C K a

@[simp] theorem zQuotientToOriginal_coordinate (i : Fin 2) :
    zQuotientToOriginal K (quotientZCoordinate K i) = zCoordinate K i := zAmbientMap_X K i

@[simp] theorem originalZToQuotient_coordinate (i : Fin 2) :
    originalZToQuotient K (zCoordinate K i) = quotientZCoordinate K i := by
  fin_cases i
  · exact (originalZToQuotient_algebraMap K _).trans (originalZPolynomialMap_inner K)
  · exact (originalZToQuotient_algebraMap K _).trans (originalZPolynomialMap_outer K)

theorem z_original_quotient_leftInverse :
    Function.LeftInverse (originalZToQuotient K) (zQuotientToOriginal K) := by
  have h : (originalZToQuotient K).comp (zQuotientToOriginal K) = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, RingHom.id_apply, zQuotientToOriginal_mk, zAmbientMap_C]
      exact originalZToQuotient_zGround K a
    · intro i
      simp only [RingHom.comp_apply, RingHom.id_apply, zQuotientToOriginal_mk, zAmbientMap_X]
      exact originalZToQuotient_coordinate K i
  intro a
  exact DFunLike.congr_fun h a

theorem z_original_quotient_rightInverse :
    Function.RightInverse (originalZToQuotient K) (zQuotientToOriginal K) := by
  have h : (zQuotientToOriginal K).comp (originalZToQuotient K) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext
      (Submonoid.powers (NodeSmoothing.parameterMap K Polynomial.X - 1))
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro a
        simp only [RingHom.comp_apply, RingHom.id_apply, originalZToQuotient_algebraMap]
        rw [originalZPolynomialMap_C_C, zQuotientToOriginal_ground]
        calc
          _ = zGround K (algebraMap (Polynomial K) (markedBaseRing K) (Polynomial.C a)) :=
            congrArg (zGround K)
              (IsScalarTower.algebraMap_apply K (Polynomial K) (markedBaseRing K) a)
          _ = _ := (zGround_algebraMap K _).trans
            (congrArg (algebraMap (Polynomial (Polynomial K)) (markedZRing K))
              ((NodeSmoothing.parameterMap K).commutes a))
      · simp only [RingHom.comp_apply, RingHom.id_apply, originalZToQuotient_algebraMap]
        change zQuotientToOriginal K (originalZPolynomialMap K (NodeAlgebra.innerX K)) = _
        rw [originalZPolynomialMap_inner, zQuotientToOriginal_coordinate]
        rfl
    · simp only [RingHom.comp_apply, RingHom.id_apply, originalZToQuotient_algebraMap]
      change zQuotientToOriginal K (originalZPolynomialMap K (NodeAlgebra.outerY K)) = _
      rw [originalZPolynomialMap_outer, zQuotientToOriginal_coordinate]
      rfl
  intro a
  exact DFunLike.congr_fun h a

/-- Both directions use the original T↦XY map and the original T−1 localization. -/
def zOriginalQuotientEquiv : baseZQuotient K ≃+* markedZRing K :=
  { zQuotientToOriginal K with
    invFun := originalZToQuotient K
    left_inv := z_original_quotient_leftInverse K
    right_inv := z_original_quotient_rightInverse K }

@[simp] theorem zOriginalQuotientEquiv_ground (a : markedBaseRing K) :
    zOriginalQuotientEquiv K (quotientZGround K a) = zGround K a :=
  zQuotientToOriginal_ground K a

@[simp] theorem zOriginalQuotientEquiv_coordinate (i : Fin 2) :
    zOriginalQuotientEquiv K (quotientZCoordinate K i) = zCoordinate K i :=
  zQuotientToOriginal_coordinate K i

/-- These maps land in the unchanged original projective family. -/
def infinityOriginalChartIso :
    Spec (CommRingCat.of (quotientRing (baseAmbient K)
      (infinityEquation (markedBaseRing K) (markedParameter K)))) ≅
      Spec (CommRingCat.of (Polynomial (markedBaseRing K))) :=
  Scheme.Spec.mapIso
    ((infinityQuotientEquiv (markedBaseRing K) (markedParameter K)).symm.toCommRingCatIso.op)

def zOriginalChartIso : Spec (CommRingCat.of (baseZQuotient K)) ≅
    Spec (CommRingCat.of (markedZRing K)) :=
  Scheme.Spec.mapIso (zOriginalQuotientEquiv K).symm.toCommRingCatIso.op

def infinityOriginalChart (b : Bool) :
    Spec (CommRingCat.of (quotientRing (baseAmbient K)
      (infinityEquation (markedBaseRing K) (markedParameter K)))) ⟶
        ProjectiveMarkedSmoothing.Family K :=
  (infinityOriginalChartIso K).hom ≫ markedPolynomialChart K b

def zOriginalChart : Spec (CommRingCat.of (baseZQuotient K)) ⟶
    ProjectiveMarkedSmoothing.Family K :=
  (zOriginalChartIso K).hom ≫ markedZChart K

@[reassoc] theorem infinityOriginalChart_identification (b : Bool) :
    (infinityOriginalChartIso K).inv ≫ infinityOriginalChart K b =
      markedPolynomialChart K b := by
  rw [infinityOriginalChart, Iso.inv_hom_id_assoc]

@[reassoc] theorem zOriginalChart_identification :
    (zOriginalChartIso K).inv ≫ zOriginalChart K = markedZChart K := by
  rw [zOriginalChart, Iso.inv_hom_id_assoc]

/-- The original p_U triangle uses precisely the T↦XY base action proved above. -/
@[reassoc] theorem zGround_original :
    markedZChart K ≫ ProjectiveMarkedSmoothing.structureMorphism K ≫ (markedBaseIso K).hom =
      Spec.map (CommRingCat.ofHom (zGround K)) := by
  apply (Iso.cancel_iso_inv_right _ _ (markedBaseIso K)).mp
  have : Mono (ProjectiveMarkedSmoothing.baseEmbedding K) := by
    change Mono (ProjectiveMarkedSmoothing.baseOpen K).ι
    infer_instance
  apply (cancel_mono (ProjectiveMarkedSmoothing.baseEmbedding K)).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [markedBaseIso_inv_base, ← ProjectiveMarkedSmoothing.base_square,
    markedZChart_total_assoc, ProjectiveZeroFiber.familyZEmbedding_base]
  change Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (Polynomial K)) (markedZRing K))) ≫
    Spec.map (CommRingCat.ofHom (NodeSmoothing.parameterMap K).toRingHom) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun φ : Polynomial K →+* markedZRing K => Spec.map (CommRingCat.ofHom φ))
    (RingHom.ext (fun p => (zGround_algebraMap K p).symm))

/-- The literal infinity quotient has the original, unchanged B scalar action. -/
@[reassoc] theorem infinityOriginalChart_ground (b : Bool) :
    infinityOriginalChart K b ≫ ProjectiveMarkedSmoothing.structureMorphism K ≫
      (markedBaseIso K).hom =
        Spec.map (CommRingCat.ofHom
          (algebraMap (markedBaseRing K)
            (quotientRing (baseAmbient K)
              (infinityEquation (markedBaseRing K) (markedParameter K))))) := by
  rw [infinityOriginalChart, Category.assoc, markedPolynomialChart_ground_assoc,
    Iso.inv_hom_id, Category.comp_id]
  change Spec.map (CommRingCat.ofHom
      (infinityQuotientEquiv (markedBaseRing K) (markedParameter K)).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (markedBaseRing K) (Polynomial (markedBaseRing K)))) = _
  rw [← Spec.map_comp]
  exact congrArg (fun φ : markedBaseRing K →+* _ => Spec.map (CommRingCat.ofHom φ))
    (RingHom.ext (fun a =>
      (infinityQuotientEquiv (markedBaseRing K) (markedParameter K)).symm.commutes a))

/-- The literal Z quotient and the original p_U use the very same ground homomorphism. -/
@[reassoc] theorem zOriginalChart_ground :
    zOriginalChart K ≫ ProjectiveMarkedSmoothing.structureMorphism K ≫ (markedBaseIso K).hom =
      Spec.map (CommRingCat.ofHom (quotientZGround K)) := by
  rw [zOriginalChart, Category.assoc, zGround_original]
  change Spec.map (CommRingCat.ofHom (zOriginalQuotientEquiv K).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (zGround K)) = _
  rw [← Spec.map_comp]
  apply congrArg (fun φ : markedBaseRing K →+* baseZQuotient K => Spec.map (CommRingCat.ofHom φ))
  apply RingHom.ext
  intro a
  exact (zOriginalQuotientEquiv K).symm_apply_eq.mpr (zOriginalQuotientEquiv_ground K a).symm

theorem wholeAwaySpecPull (i : Fin 3) (S : CommRingCat.{u})
    (a : CommRingCat.of (ProjectiveZeroFiber.FamilyChartRing K i) ⟶ S)
    (h : ⊤ ≤ (Spec.map a ≫ originalAwayChart K i) ⁻¹ᵁ wholeChart K i)
    (r : ProjectiveZeroFiber.FamilyChartRing K i) :
    (Spec.map a ≫ originalAwayChart K i).appLE (wholeChart K i) ⊤ h
      (ProjectiveSpectrum.Proj.awayToSection (ProjectiveSmoothing.grading K)
        (ProjectiveSmoothing.variableClass K i) r) =
      (Scheme.ΓSpecIso S).inv (a.hom r) := by
  have hc : (originalAwayChart K i).appLE (wholeChart K i) ⊤ (originalAwayChart_full K i) ≫
      (Spec.map a).appTop =
        (Spec.map a ≫ originalAwayChart K i).appLE (wholeChart K i) ⊤ h := by
    have he := Scheme.Hom.appLE_comp_appLE (Spec.map a) (originalAwayChart K i)
      (wholeChart K i) ⊤ ⊤ (originalAwayChart_full K i) le_top
    rw [scheme_appLE_top] at he
    exact he
  calc
    _ = (Spec.map a).appTop ((originalAwayChart K i).appLE (wholeChart K i) ⊤
      (originalAwayChart_full K i)
        (ProjectiveSpectrum.Proj.awayToSection (ProjectiveSmoothing.grading K)
          (ProjectiveSmoothing.variableClass K i) r)) :=
      (ConcreteCategory.congr_hom hc _).symm
    _ = (Spec.map a).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (ProjectiveZeroFiber.FamilyChartRing K i))).inv r) :=
        congrArg (fun z => (Spec.map a).appTop z)
          (ConcreteCategory.congr_hom (originalAwayChart_app K i) r)
    _ = _ := (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality a) r).symm

/-- Pullback of the ORIGINAL homogeneous ratio through an actual original-chart map. -/
theorem familyRatio_spec_pull (i j : Fin 3) (S : CommRingCat.{u})
    (f : Spec S ⟶ ProjectiveMarkedSmoothing.Family K)
    (a : CommRingCat.of (ProjectiveZeroFiber.FamilyChartRing K i) ⟶ S)
    (hf : f ≫ ProjectiveMarkedSmoothing.toTotal K = Spec.map a ≫ originalAwayChart K i)
    (h : ⊤ ≤ f ⁻¹ᵁ familyChart K i) :
    f.appLE (familyChart K i) ⊤ h
      (familyRatioOn K (familyChart K i) i j le_rfl) =
        (Scheme.ΓSpecIso S).inv (a.hom (originalRatioAway K i j)) := by
  have ht : ⊤ ≤ (f ≫ ProjectiveMarkedSmoothing.toTotal K) ⁻¹ᵁ wholeChart K i := h
  have hm : ⊤ ≤ (Spec.map a ≫ originalAwayChart K i) ⁻¹ᵁ wholeChart K i := by
    rw [← hf]
    exact ht
  have hc : (ProjectiveMarkedSmoothing.toTotal K).appLE (wholeChart K i) (familyChart K i)
      le_rfl ≫ f.appLE (familyChart K i) ⊤ h =
        (f ≫ ProjectiveMarkedSmoothing.toTotal K).appLE (wholeChart K i) ⊤ ht :=
    Scheme.Hom.appLE_comp_appLE f (ProjectiveMarkedSmoothing.toTotal K)
      (wholeChart K i) (familyChart K i) ⊤ le_rfl h
  calc
    _ = (f ≫ ProjectiveMarkedSmoothing.toTotal K).appLE (wholeChart K i) ⊤ ht
      (homogeneousRatio K i j) := ConcreteCategory.congr_hom hc _
    _ = (Spec.map a ≫ originalAwayChart K i).appLE (wholeChart K i) ⊤ hm
      (homogeneousRatio K i j) :=
        ConcreteCategory.congr_hom (scheme_appLE_congr _ _ hf _ _ ht hm) _
    _ = _ := wholeAwaySpecPull K i S a hm (originalRatioAway K i j)

def infinityRatioValues (b : Bool) : Fin 3 → Polynomial (markedBaseRing K) :=
  if b then ![Polynomial.C (markedParameter K) * Polynomial.X ^ 2, 1, Polynomial.X]
  else ![1, Polynomial.C (markedParameter K) * Polynomial.X ^ 2, Polynomial.X]

def zRatioValues : Fin 3 → markedZRing K := ![zCoordinate K 0, zCoordinate K 1, 1]

def infinityProjectiveMap (b : Bool) :
    ProjectiveZeroFiber.FamilyChartRing K (ProjectiveNodeComponents.activeIndex b) →+*
      Polynomial (markedBaseRing K) :=
  (Polynomial.mapRingHom (algebraMap (Polynomial K) (markedBaseRing K))).comp
    (ProjectiveZeroFiber.familyInfinityEquiv K b).toRingHom

def zProjectiveMap : ProjectiveZeroFiber.FamilyChartRing K 2 →+* markedZRing K :=
  (algebraMap (Polynomial (Polynomial K)) (markedZRing K)).comp
    (ProjectiveSmoothing.chartAffineEquiv K).toRingHom

theorem infinityProjectiveMap_ratio (b : Bool) (j : Fin 3) :
    infinityProjectiveMap K b (originalRatioAway K (ProjectiveNodeComponents.activeIndex b) j) =
      infinityRatioValues K b j := by
  change Polynomial.mapRingHom (algebraMap (Polynomial K) (markedBaseRing K))
    (ProjectiveZeroFiber.familyInfinityEquiv K b
      (ProjectiveZeroFiber.familyInfinityCoordinate K b j)) = _
  rw [ProjectiveMarkedSmoothing.familyInfinityEquiv_coordinate]
  cases b <;> fin_cases j <;>
    simp [ProjectiveMarkedSmoothing.infinityCoordinates, infinityRatioValues, markedParameter]

theorem zProjectiveMap_ratio (j : Fin 3) :
    zProjectiveMap K (originalRatioAway K 2 j) = zRatioValues K j := by
  fin_cases j
  · change algebraMap (Polynomial (Polynomial K)) (markedZRing K)
      (ProjectiveSmoothing.chartAffineEquiv K (ProjectiveSmoothing.chartCoordinate K 0)) =
        algebraMap (Polynomial (Polynomial K)) (markedZRing K) (NodeAlgebra.innerX K)
    exact congrArg (algebraMap (Polynomial (Polynomial K)) (markedZRing K))
      (ProjectiveSmoothing.chartAffineEquiv_x K)
  · change algebraMap (Polynomial (Polynomial K)) (markedZRing K)
      (ProjectiveSmoothing.chartAffineEquiv K (ProjectiveSmoothing.chartCoordinate K 1)) =
        algebraMap (Polynomial (Polynomial K)) (markedZRing K) (NodeAlgebra.outerY K)
    exact congrArg (algebraMap (Polynomial (Polynomial K)) (markedZRing K))
      (ProjectiveSmoothing.chartAffineEquiv_y K)
  · change zProjectiveMap K (originalRatioAway K 2 2) = 1
    rw [originalRatioAway_self, map_one]

/-- These are the actual original overlap opens, including empty nodal overlaps. -/
theorem infinityOriginal_overlap (b : Bool) (j : Fin 3) :
    markedPolynomialChart K b ⁻¹ᵁ familyChart K j =
      PrimeSpectrum.basicOpen (infinityRatioValues K b j) := by
  change markedPolynomialChart K b ⁻¹ᵁ
    (ProjectiveMarkedSmoothing.toTotal K ⁻¹ᵁ wholeChart K j) = _
  rw [← Scheme.Hom.comp_preimage, markedPolynomialChart_total, Scheme.Hom.comp_preimage,
    ProjectiveMarkedSmoothing.infinityEmbedding_preimage_chart, SpecMap_preimage_basicOpen]
  congr 1
  cases b <;> fin_cases j <;>
    simp [ProjectiveMarkedSmoothing.infinityCoordinates, infinityRatioValues, markedParameter]

theorem zOriginal_overlap (j : Fin 3) :
    markedZChart K ⁻¹ᵁ familyChart K j = PrimeSpectrum.basicOpen (zRatioValues K j) := by
  change markedZChart K ⁻¹ᵁ
    (ProjectiveMarkedSmoothing.toTotal K ⁻¹ᵁ wholeChart K j) = _
  rw [← Scheme.Hom.comp_preimage, markedZChart_total, Scheme.Hom.comp_preimage,
    ProjectiveMarkedSmoothing.zEmbedding_preimage_chart, SpecMap_preimage_basicOpen]
  congr 1
  fin_cases j <;> simp [zRatioValues, zCoordinate]

theorem infinityRatio_original_pull (b : Bool) (j : Fin 3) :
    (markedPolynomialChart K b).appLE
      (familyChart K (ProjectiveNodeComponents.activeIndex b)) ⊤ (markedInfinityChart_full K b)
        (familyRatioOn K (familyChart K (ProjectiveNodeComponents.activeIndex b))
          (ProjectiveNodeComponents.activeIndex b) j le_rfl) =
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (markedBaseRing K)))).inv
        (infinityRatioValues K b j) := by
  let a := CommRingCat.ofHom (infinityProjectiveMap K b)
  have hf : markedPolynomialChart K b ≫ ProjectiveMarkedSmoothing.toTotal K =
      Spec.map a ≫ originalAwayChart K (ProjectiveNodeComponents.activeIndex b) := by
    rw [markedPolynomialChart_total]
    change Spec.map (CommRingCat.ofHom
      (Polynomial.mapRingHom (algebraMap (Polynomial K) (markedBaseRing K)))) ≫
        (Spec.map (CommRingCat.ofHom (ProjectiveZeroFiber.familyInfinityEquiv K b).toRingHom) ≫
          originalAwayChart K (ProjectiveNodeComponents.activeIndex b)) = _
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  rw [familyRatio_spec_pull K _ j _ _ a hf (markedInfinityChart_full K b)]
  exact congrArg (fun r =>
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (markedBaseRing K)))).inv r)
      (infinityProjectiveMap_ratio K b j)

theorem zRatio_original_pull (j : Fin 3) :
    (markedZChart K).appLE (familyChart K 2) ⊤ (markedZChart_full K)
      (familyRatioOn K (familyChart K 2) 2 j le_rfl) =
        (Scheme.ΓSpecIso (CommRingCat.of (markedZRing K))).inv (zRatioValues K j) := by
  let a := CommRingCat.ofHom (zProjectiveMap K)
  have hf : markedZChart K ≫ ProjectiveMarkedSmoothing.toTotal K =
      Spec.map a ≫ originalAwayChart K 2 := by
    rw [markedZChart_total]
    change Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (Polynomial K)) (markedZRing K))) ≫
      (Spec.map (CommRingCat.ofHom (ProjectiveSmoothing.chartAffineEquiv K).toRingHom) ≫
        originalAwayChart K 2) = _
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  rw [familyRatio_spec_pull K 2 j _ _ a hf (markedZChart_full K)]
  exact congrArg (fun r => (Scheme.ΓSpecIso (CommRingCat.of (markedZRing K))).inv r)
    (zProjectiveMap_ratio K j)

end OriginalZ

end WP.Geometry.ConicNativeExt
