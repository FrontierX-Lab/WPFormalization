import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGlobalLaurentDual

/-! The canonical sections of an original proper nodal curve identify
with the ground dual of its original native structure-sheaf H¹. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.Prestable
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

private abbrev unitModule := SheafOfModules.unit X.ringCatSheaf

private theorem structureUnit_quasicoherent : (unitModule (X := X)).IsQuasicoherent := by
  let E : SheafOfModules.free (R := X.ringCatSheaf) PUnit ≅ unitModule (X := X) :=
    coproductUniqueIso (fun _ : PUnit ↦ unitModule (X := X))
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso E inferInstance

private abbrev canonicalGroundSections (q : X ⟶ Spec (CommRingCat.of K))
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x) [X.IsSeparated] :=
  ((affineGroundModuleSheafFunctor q).obj (actualCanonicalModuleAtlasLine A)).obj.obj (op ⊤)

private abbrev sourceChart (f : X ⟶ projectiveLine K) (i : Bool) :=
  f ⁻¹ᵁ (linePolynomialChart K i).opensRange

/-- Genuine canonical sections of the original curve are identified
with the dual of its original native structure-sheaf H¹ by the actual
Laurent residue pairing. -/
def actualCanonicalGlobalSectionsEquivNativeStructureH1Dual
    (f : X ⟶ projectiveLine K) [X.IsSeparated] [IsFinite f] [Flat f]
    [CharZero K] [AlgebraicGeometry.IsReduced X]
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame (f ≫ lineStructureMorphism K) x)
    (hC : ∀ i (x : X), x ∈ sourceChart f i →
      ∃ C : ActualProjectiveLineFixedChartMonicPresentation f i, f x ∈ C.val.openSet) :
    canonicalGroundSections (f ≫ lineStructureMorphism K) A ≃ₗ[K]
      (nativeStructureCohomology (f ≫ lineStructureMorphism K) 1 →ₗ[K] K) := by
  let M := unitModule (X := X)
  let : M.IsQuasicoherent := structureUnit_quasicoherent
  let V (_ : PUnit) : X.Opens := ⊤
  let E (i : PUnit) : M.over (V i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (V i)) :=
    Iso.refl _
  have hV : iSup V = ⊤ := by simp [V]
  exact (actualCanonicalGlobalSectionsEquivRegularLaurentDual f A hC).trans
    (actualFiniteProjectiveLine_genuineLaurentDualEquivNativeH1 f M V E hV)

/-- The true canonical sections of an original proper prestable nodal
curve over its algebraically closed characteristic-zero field are the
ground dual of its original native structure-sheaf H¹. -/
theorem exists_actualPrestableCanonicalGlobalSectionsEquivNativeH1Dual
    [X.IsSeparated] [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsReduced X] {g : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (P : PrestableFieldFibre q g)
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x) :
    Nonempty (canonicalGroundSections q A ≃ₗ[K] (nativeStructureCohomology q 1 →ₗ[K] K)) := by
  obtain ⟨f, hq, hFin, hFlat, hOpen⟩ :=
    exists_actualNodalFiniteFlatProjection_fixedChartMonicCover q P
  let : IsFinite f := hFin
  let : Flat f := hFlat
  subst q
  have hC (i : Bool) (x : X) (hx : x ∈ sourceChart f i) :
      ∃ C : ActualProjectiveLineFixedChartMonicPresentation f i, f x ∈ C.val.openSet := by
    have hi := hOpen i
    change (⨆ C : ActualProjectiveLineFixedChartMonicPresentation f i, C.val.openSet) =
      (linePolynomialChart K i).opensRange at hi
    change f x ∈ (linePolynomialChart K i).opensRange at hx
    rw [← hi] at hx
    exact Opens.mem_iSup.mp hx
  exact ⟨actualCanonicalGlobalSectionsEquivNativeStructureH1Dual f A hC⟩

/-- The actual global canonical sections have the original arithmetic
genus as their dimension over their genuine ground field. -/
theorem actualPrestableCanonicalGlobalSections_finrank
    [X.IsSeparated] [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsReduced X] {g : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (P : PrestableFieldFibre q g)
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x) :
    Module.finrank K (canonicalGroundSections q A) = g := by
  let := P.finiteH1
  obtain ⟨e⟩ := exists_actualPrestableCanonicalGlobalSectionsEquivNativeH1Dual q P A
  exact e.finrank_eq.trans (Subspace.dual_finrank_eq.trans P.genus)

end WP.AlgebraicGeometry.MarkedCurves
