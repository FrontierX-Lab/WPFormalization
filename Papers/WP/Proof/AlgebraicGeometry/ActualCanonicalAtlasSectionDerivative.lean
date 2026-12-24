import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSectionFundamentalRestriction
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Derivatives of original coefficients give genuine sections of the
original canonical line on a full affine original open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ projectiveLine K} [X.IsSeparated]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame (f ≫ lineStructureMorphism K) x)

private abbrev canon := actualCanonicalModuleAtlasLine F
private abbrev q := f ≫ lineStructureMorphism K
private abbrev ringRes {U V : X.Opens} (h : V ≤ U) := X.presheaf.map (homOfLE h).op
private abbrev modRes {U V : X.Opens} (h : V ≤ U) := openModuleRestriction (canon F) h

omit [X.IsSeparated] in
private theorem ringRes_comp {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) (a : Γ(X, U)) :
    ringRes k (ringRes h a) = ringRes (k.trans h) a := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem modRes_comp {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) (a : Γ(canon F, U)) :
    modRes F k (modRes F h a) = modRes F (k.trans h) a := by
  change (canon F).presheaf.map (homOfLE k).op ((canon F).presheaf.map (homOfLE h).op a) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private def derivativeOnFrame {U W : X.Opens} (hW : IsAffineOpen W) (h : W ≤ U)
    {j : X} (k : W ≤ (F j).originalOpen) (a : Γ(X, U)) : Γ(canon F, W) := by
  let := actualAffineMapAlgebra (hW.fromSpec ≫ q (f := f))
  exact actualCanonicalModuleAtlasLine_sectionsFundamental F hW k (D K Γ(X, W) (ringRes h a))

private theorem derivativeOnFrame_restrict {U W V : X.Opens}
    (hW : IsAffineOpen W) (hV : IsAffineOpen V) (h : W ≤ U) (k : V ≤ W)
    {j : X} (hj : W ≤ (F j).originalOpen) (a : Γ(X, U)) :
    modRes F k (derivativeOnFrame F hW h hj a) =
      derivativeOnFrame F hV (k.trans h) (k.trans hj) a := by
  unfold derivativeOnFrame
  rw [actualCanonicalAtlasSection_fundamental_restrict F hW hV k hj, ringRes_comp]

private theorem derivativeOnFrame_compare {U W : X.Opens}
    (hW : IsAffineOpen W) (h : W ≤ U) {j k : X}
    (hj : W ≤ (F j).originalOpen) (hk : W ≤ (F k).originalOpen) (a : Γ(X, U)) :
    derivativeOnFrame F hW h hj a = derivativeOnFrame F hW h hk a := by
  unfold derivativeOnFrame
  rw [actualCanonicalModuleAtlasLine_sectionsFundamental_compare F hW hj hk]

variable {U : X.Opens} (hU : IsAffineOpen U)

private abbrev V (i : X) := U ⊓ (F i).originalOpen
private abbrev hV (i : X) : IsAffineOpen (V F (U := U) i) :=
  hU.inf (F i).originalOpen_isAffine
private abbrev deriv (a : Γ(X, U)) (i : X) :=
  derivativeOnFrame F (hV F hU i) inf_le_left inf_le_right a

omit [X.IsSeparated] in
private theorem derivCover : U ≤ ⨆ i, V F (U := U) i := by
  intro x hx
  exact Opens.mem_iSup.mpr ⟨x, hx, (F x).originalOpen_mem⟩

private abbrev additiveSheaf : TopCat.Sheaf AddCommGrpCat X.carrier :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj (canon F)

private theorem existsDerivative (a : Γ(X, U)) :
    ∃ s : Γ(canon F, U), ∀ i : X,
      modRes F (show V F (U := U) i ≤ U from inf_le_left) s = deriv F hU a i := by
  have hcompat : TopCat.Presheaf.IsCompatible (additiveSheaf F).obj (V F) (deriv F hU a) := by
    intro i j
    let hW := (hV F hU i).inf (hV F hU j)
    change modRes F inf_le_left (deriv F hU a i) = modRes F inf_le_right (deriv F hU a j)
    dsimp only [deriv]
    rw [derivativeOnFrame_restrict F _ hW, derivativeOnFrame_restrict F _ hW,
      derivativeOnFrame_compare F hW]
  obtain ⟨s, hs, _⟩ := (additiveSheaf F).existsUnique_gluing' (V F) U
    (fun _ => homOfLE inf_le_left) (derivCover F) (deriv F hU a) hcompat
  exact ⟨s, hs⟩

/-- The derivative of an actual affine coefficient as a genuine
section of the original canonical line on the full affine open. -/
def actualCanonicalAtlasSectionDerivative (a : Γ(X, U)) : Γ(canon F, U) :=
  (existsDerivative F hU a).choose

private theorem derivative_frame (a : Γ(X, U)) (i : X) :
    modRes F (show V F (U := U) i ≤ U from inf_le_left)
      (actualCanonicalAtlasSectionDerivative F hU a) = deriv F hU a i :=
  (existsDerivative F hU a).choose_spec i

set_option maxHeartbeats 1200000 in
-- Compare on the actual intersections with the chosen canonical frames.
/-- The full affine derivative restricts to the literal original
fundamental differential in every actual affine refinement. -/
theorem actualCanonicalAtlasSectionDerivative_restrict {W : X.Opens}
    (hW : IsAffineOpen W) (h : W ≤ U) {j : X} (hj : W ≤ (F j).originalOpen)
    (a : Γ(X, U)) :
    letI := actualAffineMapAlgebra (hW.fromSpec ≫ q (f := f))
    modRes F h (actualCanonicalAtlasSectionDerivative F hU a) =
      actualCanonicalModuleAtlasLine_sectionsFundamental F hW hj (D K Γ(X, W) (ringRes h a)) := by
  let := actualAffineMapAlgebra (hW.fromSpec ≫ q (f := f))
  change modRes F h (actualCanonicalAtlasSectionDerivative F hU a) =
    derivativeOnFrame F hW h hj a
  let O (i : X) := W ⊓ V F (U := U) i
  have hO : W ≤ iSup O := by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨x, hx, h hx, (F x).originalOpen_mem⟩
  apply (additiveSheaf F).eq_of_locally_eq' O W (fun i => homOfLE inf_le_left) hO
  intro i
  let hOa := hW.inf (hV F hU i)
  let hu : O i ≤ W := inf_le_left
  let hv : O i ≤ V F (U := U) i := inf_le_right
  change modRes F hu (modRes F h (actualCanonicalAtlasSectionDerivative F hU a)) =
    modRes F hu (derivativeOnFrame F hW h hj a)
  rw [derivativeOnFrame_restrict F hW hOa h hu hj,
    modRes_comp F h hu, ← modRes_comp F (show V F (U := U) i ≤ U from inf_le_left) hv,
    derivative_frame F hU a i]
  dsimp only [deriv]
  rw [derivativeOnFrame_restrict F _ hOa _ hv, derivativeOnFrame_compare F hOa]

/-- Restriction between full affine original opens carries the global
canonical derivative to the derivative of the original ring restriction. -/
theorem actualCanonicalAtlasSectionDerivative_restrict_affine {W : X.Opens}
    (hW : IsAffineOpen W) (h : W ≤ U) (a : Γ(X, U)) :
    modRes F h (actualCanonicalAtlasSectionDerivative F hU a) =
      actualCanonicalAtlasSectionDerivative F hW (ringRes h a) := by
  let O (i : X) := W ⊓ (F i).originalOpen
  have hO : W ≤ iSup O := by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨x, hx, (F x).originalOpen_mem⟩
  apply (additiveSheaf F).eq_of_locally_eq' O W (fun i => homOfLE inf_le_left) hO
  intro i
  let hOa := hW.inf (F i).originalOpen_isAffine
  let hu : O i ≤ W := inf_le_left
  let hv : O i ≤ (F i).originalOpen := inf_le_right
  change modRes F hu (modRes F h (actualCanonicalAtlasSectionDerivative F hU a)) =
    modRes F hu (actualCanonicalAtlasSectionDerivative F hW (ringRes h a))
  rw [modRes_comp, actualCanonicalAtlasSectionDerivative_restrict F hU hOa (hu.trans h) hv,
    actualCanonicalAtlasSectionDerivative_restrict F hW hOa hu hv, ringRes_comp]

end WP.AlgebraicGeometry.MarkedCurves
