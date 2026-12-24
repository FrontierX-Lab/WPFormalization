import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLineEventualNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalOrderedCechPositiveExactFromH1

/-! All positive ordered groups of the actual high-power line on
an original geometric nodal curve vanish simultaneously. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsNoetherian X] [X.IsSeparated] [IsReduced X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {g : ℕ} (P : PrestableFieldFibre q g)
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (B : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
  (L : X.Modules) {ι : Type} (O : ι → X.Opens)
  (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev M := actualCanonicalModuleAtlasLine B
private abbrev f (j : Fin (n + 1)) :=
  actualNormalizationComponentι q e j ≫ (actualGenericStalkCoproductMap X).fromNormalization
private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev power (d : ℕ) := actualZariskiGluedLine O (fun i j => u L O F i j ^ d)

include P in
/-- Eventual native H¹ vanishing forces eventual positive exactness
on every original finite affine ordered Čech cover. -/
theorem exists_actualNodalFramedLinePower_orderedCech_positiveExact
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (hZero : ActualNormalizedFramedModuleHasZeroSections q e L)
    (hFinite : ∀ j : Fin (n + 1),
      Module.Finite K (((affineGroundModuleSheafFunctor (f q e j ≫ q)).obj
        ((Scheme.Modules.pullback (f q e j)).obj (M q B))).obj.obj (op ⊤))) :
    ∃ m : ℕ, ∀ d : ℕ, m ≤ d →
      ∀ {v : ℕ} (V : Fin v → X.Opens), iSup V = ⊤ → (∀ i, IsAffineOpen (V i)) →
        actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
          ((affineGroundModuleSheafFunctor q).obj (power L O F d)) V) := by
  obtain ⟨m, hm⟩ := exists_actualNodalFramedLinePower_nativeH1_subsingleton
    q P e B L O F hO hAff hZero hFinite
  refine ⟨m, fun d hd v V hV hAffV => ?_⟩
  let D := power L O F d
  let _ : D.IsLocallyFree := actualZariskiLinePower_locallyFree O F hO d
  let _ : D.IsQuasicoherent := inferInstance
  exact actualNodal_orderedCech_positiveExact_of_nativeH1_zero
    q P.nodal P.dimension.le e D V hV hAffV (hm d hd)

end WP.AlgebraicGeometry.MarkedCurves
