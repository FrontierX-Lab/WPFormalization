import Papers.WP.Proof.AlgebraicGeometry.ActualClosedDivisorNativeConnecting
import Papers.WP.Proof.External.Classical.ActualCutExactSequenceEuler
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-!
# Linear cohomology sequence for actual scheme modules

Each map acts on the native sheaf cohomology of a module on the scheme.
The ground action is induced by its structure morphism. Naturality of the
connecting map identifies the scalar actions on both sides in every degree.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

private abbrev G := affineGroundModuleSheafFunctor q
private abbrev U := SheafOfModules.toSheaf X.ringCatSheaf

private theorem scalar_commutes {M N : X.Modules} (u : M ⟶ N) (a : K) :
    coefficientAction ((G q).obj M) a ≫ (U (X := X)).map u =
      (U (X := X)).map u ≫ coefficientAction ((G q).obj N) a := by
  let f := (G q).map u
  ext V z
  let z' : ((G q).obj M).obj.obj V := z
  change (f.hom.app V).hom (a • z') = a • (f.hom.app V).hom z'
  exact (f.hom.app V).hom.map_smul a z'

/-- The true cohomology functor map, including its ground linearity. -/
def nativeMap {M N : X.Modules} (u : M ⟶ N) (n : ℕ) :
    actualNativeAffineModuleCohomology q M n →ₗ[K]
      actualNativeAffineModuleCohomology q N n := by
  let _ := structureHasExt X
  let f := (U (X := X)).map u
  refine { __ := Sheaf.H.map f n, map_smul' := ?_ }
  intro a x
  change Sheaf.H.map f n (Sheaf.H.map (coefficientAction ((G q).obj M) a) n x) =
    Sheaf.H.map (coefficientAction ((G q).obj N) a) n (Sheaf.H.map f n x)
  exact (Sheaf.H.map_comp_apply (coefficientAction ((G q).obj M) a) f x).symm.trans
    ((congrArg (fun v => Sheaf.H.map v n x) (scalar_commutes q u a)).trans
      (Sheaf.H.map_comp_apply f (coefficientAction ((G q).obj N) a) x))

variable (S : ShortComplex X.Modules) (h : S.ShortExact)

/-- The native connecting map advances the cohomological degree by one. -/
def nativeBoundary (n : ℕ) :
    actualNativeAffineModuleCohomology q S.X₃ n →ₗ[K]
      actualNativeAffineModuleCohomology q S.X₁ (n + 1) := by
  let _ := structureHasExt X
  let C := schemeModuleUnderlyingAbComplex S
  let hC := shortExact_schemeModuleUnderlyingAb S h
  refine { __ := Sheaf.H.δ hC n (n + 1) rfl, map_smul' := ?_ }
  intro a x
  let e : C ⟶ C := ⟨coefficientAction ((G q).obj S.X₁) a,
    coefficientAction ((G q).obj S.X₂) a, coefficientAction ((G q).obj S.X₃) a,
    scalar_commutes q S.f a, scalar_commutes q S.g a⟩
  exact Sheaf.H.δ_naturality n (n + 1) rfl hC hC e x

private theorem abExact {C : ShortComplex Ab.{0}} (h : C.Exact) :
    Function.Exact (ConcreteCategory.hom C.f) (ConcreteCategory.hom C.g) := by
  intro y
  constructor
  · exact C.ab_exact_iff.mp h y
  · rintro ⟨x, rfl⟩
    exact congrArg (fun f => f x) C.zero

include h in
theorem nativeMap_injective : Function.Injective (nativeMap q S.f 0) := by
  let _ := structureHasExt X
  let C := schemeModuleUnderlyingAbComplex S
  let hC := shortExact_schemeModuleUnderlyingAb S h
  let : Mono C.f := hC.mono_f
  let e := Sheaf.H.equiv₀ C.X₁ (isTerminalTop : IsTerminal (⊤ : X.Opens))
  have hi := (AddCommGrpCat.mono_iff_injective (C.f.hom.app (op ⊤))).mp inferInstance
  intro x y he
  change Sheaf.H.map C.f 0 x = Sheaf.H.map C.f 0 y at he
  apply e.injective
  apply hi
  exact (Sheaf.H.equiv₀_naturality isTerminalTop C.f x).trans
    ((congrArg (Sheaf.H.equiv₀ C.X₂ isTerminalTop) he).trans
      (Sheaf.H.equiv₀_naturality isTerminalTop C.f y).symm)

include h in
theorem nativeMap_exact (n : ℕ) :
    Function.Exact (nativeMap q S.f n) (nativeMap q S.g n) := by
  let _ := structureHasExt X
  exact abExact (Sheaf.H.longSequence_exact₂' (shortExact_schemeModuleUnderlyingAb S h) n)

theorem nativeMap_boundary_exact (n : ℕ) :
    Function.Exact (nativeMap q S.g n) (nativeBoundary q S h n) := by
  let _ := structureHasExt X
  exact abExact (Sheaf.H.longSequence_exact₃'
    (shortExact_schemeModuleUnderlyingAb S h) n (n + 1) rfl)

theorem nativeBoundary_map_exact (n : ℕ) :
    Function.Exact (nativeBoundary q S h n) (nativeMap q S.f (n + 1)) := by
  let _ := structureHasExt X
  exact abExact (Sheaf.H.longSequence_exact₁'
    (shortExact_schemeModuleUnderlyingAb S h) n (n + 1) rfl)

include h in
theorem nativeMap_surjective (n : ℕ)
    (hz : Subsingleton (actualNativeAffineModuleCohomology q S.X₃ n)) :
    Function.Surjective (nativeMap q S.f n) := by
  intro y
  exact (nativeMap_exact q S h n y).mp (Subsingleton.elim _ _)

end WP.NefFoundations.NativeCuts
