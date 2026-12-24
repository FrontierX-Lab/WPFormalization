import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFiniteDualLaurentOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechQuotientComparison

/-! Sections of the actual original canonical line on the entire curve
are exactly the compatible finite duals on the two original charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace LaurentPolynomial TensorProduct
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K)
  [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame (f ≫ lineStructureMorphism K) x)

private abbrev targetChart (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev targetOverlap := (lineOverlap K).opensRange
private abbrev sourceChart (i : Bool) := f ⁻¹ᵁ targetChart (K := K) i
private abbrev sourceOverlap := f ⁻¹ᵁ targetOverlap (K := K)
private abbrev chartCoeff (i : Bool) := Γ(projectiveLine K, targetChart (K := K) i)
private abbrev overlapCoeff := Γ(projectiveLine K, targetOverlap (K := K))
private abbrev chartRing (i : Bool) := Γ(X, sourceChart f i)
private abbrev overlapRing := Γ(X, sourceOverlap f)
private abbrev canon := actualCanonicalModuleAtlasLine F
private abbrev q := f ≫ lineStructureMorphism K
private abbrev G := (affineGroundModuleSheafFunctor (q f)).obj (canon f F)
private abbrev Z (U : X.Opens) := (G f F).obj.obj (op U)

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem compareOverlap : sourceChart f false ⊓ sourceChart f true = sourceOverlap f := by
  rw [← f.preimage_inf, ← lineOverlap_range]

private abbrev overlapLE (i : Bool) : sourceOverlap f ≤ sourceChart f i := by
  rw [← compareOverlap f]
  cases i
  · exact inf_le_left
  · exact inf_le_right

local instance globalDualChartAction (i : Bool) : Algebra (chartCoeff (K := K) i) (chartRing f i) :=
  (f.app (targetChart (K := K) i)).hom.toAlgebra
local instance globalDualOverlapAction : Algebra (overlapCoeff (K := K)) (overlapRing f) :=
  (f.app (targetOverlap (K := K))).hom.toAlgebra

private abbrev chartDual (i : Bool) := Module.Dual (chartCoeff (K := K) i) (chartRing f i)
private abbrev overlapDual := Module.Dual (overlapCoeff (K := K)) (overlapRing f)
local instance globalDualChartModule (i : Bool) : Module (chartRing f i) (chartDual f i) :=
  actualFiniteAlgebraDualModule
local instance globalDualOverlapModule : Module (overlapRing f) (overlapDual f) :=
  actualFiniteAlgebraDualModule

local instance globalDualChartGround (i : Bool) : Module K (chartDual f i) :=
  Module.compHom _ (affineGroundConstants (q f) (sourceChart f i)).hom
local instance globalDualOverlapGround : Module K (overlapDual f) :=
  Module.compHom _ (affineGroundConstants (q f) (sourceOverlap f)).hom

variable (hC : ∀ i (x : X), x ∈ sourceChart f i →
  ∃ C : ActualProjectiveLineFixedChartMonicPresentation f i, f x ∈ C.val.openSet)

private def chartEquiv (i : Bool) : Z f F (sourceChart f i) ≃ₗ[K] chartDual f i := by
  let e := actualCanonicalFiniteDualChartSectionsEquiv f F i (hC i)
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro k x
  change e (k • x) = affineGroundConstants (q f) (sourceChart f i) k • e x
  rw [affineGroundModuleSheafFunctor_smul, map_smul]

private def overlapEquiv (i : Bool) : Z f F (sourceOverlap f) ≃ₗ[K] overlapDual f := by
  let e := actualCanonicalFiniteDualLaurentOverlapEquiv f F i (hC i)
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro k x
  change e (k • x) = affineGroundConstants (q f) (sourceOverlap f) k • e x
  rw [affineGroundModuleSheafFunctor_smul, map_smul]

private abbrev res (i : Bool) :=
  ((G f F).obj.map (homOfLE (overlapLE f i)).op).hom

/-- The chart finite-dual restriction to the literal original Laurent
overlap, with the original ground action. -/
def actualCanonicalChartDualRestriction (i : Bool) : chartDual f i →ₗ[K] overlapDual f :=
  (overlapEquiv f F hC i).toLinearMap.comp
    ((res f F i).comp (chartEquiv f F hC i).symm.toLinearMap)

/-- The original canonical chart dual restriction is literal scalar
extension to the same original Laurent overlap ring. -/
theorem actualCanonicalChartDualRestriction_apply (i : Bool) (a : chartDual f i) :
    letI := actualFiniteProjectiveLineDualOverlapAlgebra f i
    actualCanonicalChartDualRestriction f F hC i a =
      actualFiniteProjectiveLineDualOverlapEquiv f i ((1 : overlapRing f) ⊗ₜ[chartRing f i] a) := by
  let := actualFiniteProjectiveLineDualOverlapAlgebra f i
  let e := actualCanonicalFiniteDualChartSectionsEquiv f F i (hC i)
  change actualCanonicalFiniteDualLaurentOverlapEquiv f F i (hC i)
      (openModuleRestriction (canon f F) (overlapLE f i) (e.symm a)) = _
  rw [actualCanonicalFiniteDualLaurentOverlapEquiv_restrict, LinearEquiv.apply_symm_apply]

private def scaleOverlap (b : overlapRing f) : overlapDual f →ₗ[K] overlapDual f where
  toFun := fun x => b • x
  map_add' := smul_add b
  map_smul' a x := smul_comm b (affineGroundConstants (q f) (sourceOverlap f) a) x

private abbrev transition := -(actualLineOverlapCoefficient f (T (-2)))

/-- The two whole original chart duals are compatible if and only if
their actual Laurent restrictions, in one original differential frame,
have zero difference. -/
def actualCanonicalFiniteDualDifference :
    chartDual f false × chartDual f true →ₗ[K] overlapDual f :=
  (-((scaleOverlap f (transition f)).comp
    (actualCanonicalChartDualRestriction f F hC false))).coprod
    (actualCanonicalChartDualRestriction f F hC true)

set_option maxRecDepth 4200 in
set_option maxHeartbeats 2750000 in
-- Compare each genuine section restriction after the original overlap equality.
private theorem finiteDualDifference_compare
    (z : Z f F (sourceChart f false) × Z f F (sourceChart f true)) :
    (overlapEquiv f F hC true)
        (((G f F).obj.map (eqToHom (compareOverlap f).symm).op)
          (actualTwoOpenDifference (G f F) (sourceChart f) z)) =
      actualCanonicalFiniteDualDifference f F hC
        (((chartEquiv f F hC false).prodCongr (chartEquiv f F hC true)) z) := by
  let e := ((G f F).obj.mapIso (eqToIso (compareOverlap f).symm).op).toLinearEquiv
  have hr (i : Bool) (h : sourceChart f false ⊓ sourceChart f true ≤ sourceChart f i)
      (x : Z f F (sourceChart f i)) :
      e (((G f F).obj.map (homOfLE h).op) x) = res f F i x := by
    change ((G f F).obj.map (eqToHom (compareOverlap f).symm).op)
      (((G f F).obj.map (homOfLE h).op) x) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  let d := actualTwoOpenDifference (G f F) (sourceChart f)
  have hd : e (d z) = res f F true z.2 - res f F false z.1 := by
    change e (((G f F).obj.map (homOfLE inf_le_right).op) z.2 -
      ((G f F).obj.map (homOfLE inf_le_left).op) z.1) = _
    rw [map_sub, hr true inf_le_right, hr false inf_le_left]
  have hz (i : Bool) (x : Z f F (sourceChart f i)) :
      actualCanonicalChartDualRestriction f F hC i (chartEquiv f F hC i x) =
        overlapEquiv f F hC i (res f F i x) := by
    change overlapEquiv f F hC i (res f F i
      ((chartEquiv f F hC i).symm (chartEquiv f F hC i x))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hh := DFunLike.congr_fun
    (actualCanonicalFiniteDualLaurentOverlapEquiv_coordinateChange f F (hC false) (hC true))
    (res f F false z.1)
  change (overlapEquiv f F hC true) (res f F false z.1) =
    (transition f) • (overlapEquiv f F hC false) (res f F false z.1) at hh
  have hp : actualCanonicalFiniteDualDifference f F hC
      (((chartEquiv f F hC false).prodCongr (chartEquiv f F hC true)) z) =
        overlapEquiv f F hC true (res f F true z.2) -
          (transition f) • overlapEquiv f F hC false (res f F false z.1) := by
    change -((transition f) • actualCanonicalChartDualRestriction f F hC false
      (chartEquiv f F hC false z.1)) +
      actualCanonicalChartDualRestriction f F hC true (chartEquiv f F hC true z.2) = _
    rw [hz false, hz true, sub_eq_neg_add]
  change overlapEquiv f F hC true (e (d z)) = _
  rw [hd, map_sub, hh]
  exact hp.symm

set_option maxHeartbeats 950000 in
-- Use genuine original section restriction and uniqueness of two-open gluing.
private def canonicalTopEquivKernel (hCover : iSup (sourceChart f) = ⊤) :
    Z f F ⊤ ≃ₗ[K] (actualTwoOpenDifference (G f F) (sourceChart f)).ker := by
  let C := sourceChart f
  let M := G f F
  let t (i : Bool) := (M.obj.map (homOfLE (show C i ≤ ⊤ from le_top)).op).hom
  let δ := actualTwoOpenDifference M C
  have h (a : Z f F ⊤) : (t false a, t true a) ∈ δ.ker := by
    change (M.obj.map (homOfLE inf_le_right).op) (t true a) -
      (M.obj.map (homOfLE inf_le_left).op) (t false a) = 0
    apply sub_eq_zero.mpr
    have h₀ : (homOfLE (show C true ≤ ⊤ from le_top)).op ≫
        (homOfLE (show C false ⊓ C true ≤ C true from inf_le_right)).op =
      (homOfLE (show C false ≤ ⊤ from le_top)).op ≫
        (homOfLE (show C false ⊓ C true ≤ C false from inf_le_left)).op :=
      Subsingleton.elim _ _
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using
      ConcreteCategory.congr_hom (congrArg M.obj.map h₀) a
  let e := ((t false).prod (t true)).codRestrict δ.ker h
  refine LinearEquiv.ofBijective e ⟨?_, ?_⟩
  · intro a b hab
    have hp : (t false a, t true a) = (t false b, t true b) := congrArg Subtype.val hab
    apply M.eq_of_locally_eq' C ⊤ (fun _ => homOfLE le_top) hCover.ge a b
    intro i
    cases i
    · exact congrArg Prod.fst hp
    · exact congrArg Prod.snd hp
  · intro a
    obtain ⟨b, h₀, h₁⟩ := exists_topSection_of_actualTwoOpenDifference_zero M C hCover a.property
    exact ⟨b, Subtype.ext (Prod.ext h₀ h₁)⟩

set_option maxHeartbeats 1400000 in
-- Identify the kernels of the two literal differences using the whole chart isomorphisms.
/-- Whole original canonical sections identify to the compatible pair
of genuine finite duals across the two full original affine charts. -/
def actualCanonicalGlobalSectionsEquivFiniteDualPairs :
    Z f F ⊤ ≃ₗ[K] (actualCanonicalFiniteDualDifference f F hC).ker := by
  let δ := actualTwoOpenDifference (G f F) (sourceChart f)
  let δ' := actualCanonicalFiniteDualDifference f F hC
  let E := (chartEquiv f F hC false).prodCongr (chartEquiv f F hC true)
  let e := ((G f F).obj.mapIso (eqToIso (compareOverlap f).symm).op).toLinearEquiv
  let H := e.trans (overlapEquiv f F hC true)
  have hD (z : Z f F (sourceChart f false) × Z f F (sourceChart f true)) :
      H (δ z) = δ' (E z) := finiteDualDifference_compare f F hC z
  have hKer : δ.ker.map E.toLinearMap = δ'.ker := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      change δ v = 0 at hv
      change δ' (E v) = 0
      rw [← hD, hv, map_zero]
    · intro hz
      obtain ⟨v, rfl⟩ := E.surjective z
      refine ⟨v, ?_, rfl⟩
      apply H.injective
      change H (δ v) = H 0
      rw [hD, map_zero]
      exact hz
  have hCover : iSup (sourceChart f) = ⊤ :=
    f.iSup_preimage_eq_top (lineTwoChartCover K).iSup_opensRange
  let eKer : (δ.ker.map E.toLinearMap) ≃ₗ[K] δ'.ker := by
    rw [hKer]
  exact (canonicalTopEquivKernel f F hCover).trans
    ((Submodule.equivMapOfInjective E.toLinearMap E.injective δ.ker).trans eKer)

end WP.AlgebraicGeometry.MarkedCurves
