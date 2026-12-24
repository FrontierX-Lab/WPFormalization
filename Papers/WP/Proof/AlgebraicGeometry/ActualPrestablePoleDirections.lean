import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricUnitPoleColumns
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableExclusivePoleSections
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectionPoleCechDetection

/-! Relative double poles from the actual geometric combinations of the unit pole columns. -/

noncomputable section

namespace WP.AlgebraicGeometry.MarkedCurves

section PrestablePoleColumnSelection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Opposite TensorProduct
open WP.AlgebraicGeometry.AffineH1 WP.Geometry.Prestable

variable {R : Type} [CommRing R] {g n m : ℕ}
  (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n) [F.curve.IsSeparated]
  (U : Fin m → F.curve.Opens) (B : F.curve.Opens) (hOff : ∀ i j, i ≠ j → U i ⊓ U j ≤ B)
  (hAff : ∀ i, IsAffineOpen (U i))
  (t : ∀ i, Γ(F.curve, U i)) (hbasic : ∀ i, F.curve.basicOpen (t i) = U i ⊓ B)
  (K : Type) [Field K] [Algebra R K] {Y : Scheme.{0}}
  (p : Y ⟶ Spec (CommRingCat.of K)) (h : Y ⟶ F.curve)
  (H : IsPullback h p F.projection (Spec.map (CommRingCat.ofHom (algebraMap R K))))

private abbrev M {A : Type} [CommRing A] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of A)) :=
  (affineGroundModuleSheafFunctor q).obj (SheafOfModules.unit X.ringCatSheaf)
private abbrev z := actualSimplePoleColumn F.projection U B t hbasic
private abbrev C := actualPrestablePoleCech F U
private abbrev V (i : Fin m) := h ⁻¹ᵁ U i
private abbrev E := actualFiniteOrderedCechComplex (M p) (V F U h)
private abbrev boundaries := LinearMap.range ((E F U K p h).d 0 1).hom
private abbrev u := actualStructureAugmentedCechCartesianEquiv F.projection U hAff H 2
private abbrev pole :=
  (LinearMap.ker ((C F U).d 1 2).hom).subtype.comp
    (actualExclusivePoleOrderedCycle (M F.projection) U B hOff)

/-- This is the original column over the base ring evaluated on the actual geometric fibre. -/
def actualGeometricUnitPoleColumn (j : Fin m) : (E F U K p h).X 1 :=
  u F U hAff K p h H ((1 : K) ⊗ₜ[R] pole F U B hOff (z F U B t hbasic j))

variable {L : Type} [AddCommGroup L] [Module K L]
  (a : Basis (Fin g) K L) (T : L →ₗ[K] (E F U K p h).X 1)
  (hT : ∀ v, T v ∈ boundaries F U K p h → v = 0)
  (hs : ∀ i, ∃ α : Fin m → K,
    T (a i) - ∑ j, α j • actualGeometricUnitPoleColumn F U B hOff hAff t hbasic K p h H j ∈
      boundaries F U K p h)

include hT hs

set_option maxHeartbeats 1600000 in
-- Use the actual comparison on this Cartesian fibre to read independence over the base.
/-- Only the selected indices descend. The coefficients expressing the geometric
basis in terms of unit poles are never required to belong to the original local ring. -/
theorem exists_actualPrestablePoleColumns_independent :
    ∃ j : Fin g ↪ Fin m,
      let w := actualPoleColumnMap (R := R) (z F U B t hbasic) j
      Function.Injective (actualPoleScalarClassMap (C F U) K
        (actualExclusivePoleDirections F U B hOff w)
        (actualExclusivePoleDirections_cycle F U B hOff w)) := by
  obtain ⟨j, hj⟩ := exists_actualPoleColumnMap_independent (boundaries F U K p h)
    (pole F U B hOff) (u F U hAff K p h H).toLinearMap (z F U B t hbasic) a T hT hs
  let w := actualPoleColumnMap (R := R) (z F U B t hbasic) j
  refine ⟨j, ?_⟩
  apply (actualPoleScalarClassMap_injective_iff (C F U) K
    (actualExclusivePoleDirections F U B hOff w)
    (actualExclusivePoleDirections_cycle F U B hOff w)).mpr
  rintro v ⟨x, hx⟩
  apply hj
  have hcomm := actualStructureAugmentedCechCartesianEquiv_d F.projection U hAff H 1 x
  rw [actualStructureAugmentedOrderedCech_d_succ, actualStructureAugmentedOrderedCech_d_succ]
    at hcomm
  exact ⟨actualStructureAugmentedCechCartesianEquiv F.projection U hAff H 1 x,
    hcomm.symm.trans (congrArg (u F U hAff K p h H) hx)⟩

set_option maxHeartbeats 1650000 in
-- The selected original directions are the same ones used in the simple-pole clearing formula.
/-- Independent geometric combinations give simultaneous double poles with unit leading
term on every original pole chart, through an index selection over the local ring. -/
theorem exists_actualPrestableDoublePoles_of_geometricColumns
    [Algebra ℚ R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra (IsLocalRing.ResidueField R) K] [IsScalarTower R (IsLocalRing.ResidueField R) K]
    (s : Spec (CommRingCat.of R) ⟶ F.curve) (hsec : s ≫ F.projection = 𝟙 _)
    (hU : iSup U = ⊤) :
    ∃ f : Γ(F.curve, B), ∀ i, ∃ x : Γ(F.curve, U i),
      actualPoleRestrict (show U i ⊓ B ≤ U i from inf_le_left) (t i) ^ 2 *
        actualPoleRestrict inf_le_right f = actualPoleRestrict inf_le_left (1 + t i * x) := by
  obtain ⟨j, hj⟩ := exists_actualPrestablePoleColumns_independent F U B hOff hAff
    t hbasic K p h H a T hT hs
  let w := actualPoleColumnMap (R := R) (z F U B t hbasic) j
  exact exists_actualPrestableSimultaneousDoublePoles F U B hOff w s hsec K hU hAff hj t hbasic
    (actualSimplePoleColumn_selected_simple F.projection U B t hbasic j)

end PrestablePoleColumnSelection

section PrestableGeometricPoleMatrix

/-! From the residues of the original projection on a geometric fibre to relative double poles. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Opposite TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents WP.Geometry.Prestable
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

variable {R : Type} [CommRing R] {g n m : ℕ}
  (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
  (U : Fin m → F.curve.Opens) (B : F.curve.Opens) (hOff : ∀ i j, i ≠ j → U i ⊓ U j ≤ B)
  (t : ∀ j, Γ(F.curve, U j)) (hbasic : ∀ j, F.curve.basicOpen (t j) = U j ⊓ B)
  (K : Type) [Field K] {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of K)) (h : Y ⟶ F.curve)

private abbrev V₂ (j : Fin m) := h ⁻¹ᵁ U j
private abbrev D := h ⁻¹ᵁ B
private abbrev off := actualExclusivePolePullback_off h U B hOff
private abbrev M₂ := affineGroundStructureModuleSheaf p
private abbrev P := ActualExclusivePoleParts (M₂ K p) (V₂ F U h) (D F B h)
private abbrev Z := actualExclusivePoleOrderedCycle (M₂ K p) (V₂ F U h) (D F B h)
  (off F U B hOff h)
private abbrev E₂ := actualFiniteOrderedCechComplex (M₂ K p) (V₂ F U h)
private abbrev unitPart (j : Fin m) : P F U B K p h :=
  actualExclusivePolePullback F.projection p h U B
    (actualSimplePoleColumn F.projection U B t hbasic j)

/-- The coefficients of a geometric residue row belong only to the geometric field.
Each column in the row is the pullback of an original unit principal part. -/
def actualGeometricSimplePoleSum (α : Fin m → K) : P F U B K p h :=
  ∑ j, α j • unitPart F U B t hbasic K p h j

variable [Algebra R K] (H : IsPullback h p F.projection
  (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  [F.curve.IsSeparated] (hAff : ∀ i, IsAffineOpen (U i))

set_option maxHeartbeats 1600000 in
-- The cochain comparison in degree one is the second term of the augmented complex.
/-- Reading a geometric row after taking its ordered cycle gives the same row of
the actual unit columns computed by Cartesian scalar extension. -/
theorem actualGeometricSimplePoleSum_cycle (α : Fin m → K) :
    (Z F U B hOff K p h (actualGeometricSimplePoleSum F U B t hbasic K p h α)).val =
      ∑ j, α j • actualGeometricUnitPoleColumn F U B hOff hAff t hbasic K p h H j := by
  let e := (LinearMap.ker ((E₂ F U K p h).d 1 2).hom).subtype
  change e (Z F U B hOff K p h (∑ j, α j • unitPart F U B t hbasic K p h j)) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul]
  apply congrArg (α j • ·)
  exact (actualExclusivePoleOrderedCycle_cartesian F.projection p h H U B hOff hAff
    (actualSimplePoleColumn F.projection U B t hbasic j)).symm

variable (f : Y ⟶ projectiveLine K)
private abbrev O (l : Bool) := f ⁻¹ᵁ (linePolynomialChart K l).opensRange

include hAff hOff H

set_option maxHeartbeats 3200000 in
-- Relate the scalar columns, the repeated cover and the original ordered complex in one fibre.
/-- A two-chart presentation of a basis with matching residues gives a function on
the relative complement. The geometric coefficients only select original columns. -/
theorem exists_actualPrestableDoublePoles_of_projectionResidues
    [Algebra ℚ R] [IsLocalRing R] [IsNoetherianRing R] [IsFinite f]
    [Algebra (IsLocalRing.ResidueField R) K] [IsScalarTower R (IsLocalRing.ResidueField R) K]
    [IsReduced (Y)] [QuasiCompact (D F B h).ι]
    (s : Spec (CommRingCat.of R) ⟶ F.curve) (hsec : s ≫ F.projection = 𝟙 _)
    (hU : iSup U = ⊤) (hDense : Dense (D F B h : Set (Y)))
    (b : Basis (Fin g) K (nativeStructureCohomology p 1))
    (w : Fin g → Γ(Y, O K f false ⊓ O K f true))
    (hw : ∀ i, actualProjectionOverlapNativeClass p f (w i) = b i)
    (u : Γ(Y, O K f false ⊓ O K f true)) (d : ∀ l, Γ(Y, O K f l))
    (htrans : actualPoleRestrict inf_le_left (d false) =
      u * actualPoleRestrict inf_le_right (d true))
    (hd : ∀ l, O K f l ⊓ D F B h ≤ (Y).basicOpen (d l))
    (x : Fin g → ∀ l, Γ(Y, O K f l))
    (hx : ∀ i, actualPoleRestrict inf_le_left (d false) * w i =
      actualPoleRestrict inf_le_left (x i false) - u * actualPoleRestrict inf_le_right (x i true))
    (hz : ∀ i, ∃ α : Fin m → K,
      ActualProjectionPoleResiduesMatch p f (V₂ F U h) (D F B h) d (x i)
        (actualGeometricSimplePoleSum F U B t hbasic K p h α)) :
    ∃ l : Γ(F.curve, B), ∀ i, ∃ a : Γ(F.curve, U i),
      actualPoleRestrict (show U i ⊓ B ≤ U i from inf_le_left) (t i) ^ 2 *
        actualPoleRestrict inf_le_right l = actualPoleRestrict inf_le_left (1 + t i * a) := by
  choose α hα using hz
  let z := fun i => actualGeometricSimplePoleSum F U B t hbasic K p h (α i)
  let T := actualProjectionPoleCombination p (V₂ F U h) (D F B h) (off F U B hOff h) z
  have hV : iSup (V₂ F U h) = ⊤ := h.iSup_preimage_eq_top hU
  have hT := actualProjectionPoleCombination_detects p f (V₂ F U h) (D F B h)
    (off F U B hOff h) hV hDense b w hw u d htrans hd x hx z hα
  refine exists_actualPrestableDoublePoles_of_geometricColumns F U B hOff hAff t hbasic K p h H
    (Pi.basisFun K (Fin g)) T hT ?_ s hsec hU
  intro i
  refine ⟨α i, ?_⟩
  have he : T (Pi.basisFun K (Fin g) i) =
      ∑ j, α i j • actualGeometricUnitPoleColumn F U B hOff hAff t hbasic K p h H j :=
    (actualProjectionPoleCombination_basis p (V₂ F U h) (D F B h)
      (off F U B hOff h) z i).trans
        (actualGeometricSimplePoleSum_cycle F U B hOff t hbasic K p h H hAff (α i))
  have hzero {y : (E F U K p h).X 1} (hy : y = 0) : y ∈ boundaries F U K p h := by
    subst y
    exact Submodule.zero_mem _
  exact hzero (sub_eq_zero.mpr he)

end PrestableGeometricPoleMatrix

end WP.AlgebraicGeometry.MarkedCurves
