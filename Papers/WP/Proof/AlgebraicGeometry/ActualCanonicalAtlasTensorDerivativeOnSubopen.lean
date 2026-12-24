import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFrameTensorDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFrameTopDerivative

/-! An original affine derivative still reads as its literal tensor
when its actual canonical section is restricted to a smaller open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of K)}
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) (x : X)
  {T : Type} [CommRing T] [Algebra (F x).ring T]
  (a : (F x).ring ⟶ CommRingCat.of T) (ha : a.hom = algebraMap (F x).ring T)

private abbrev O := (F x).originalOpen
private abbrev M := actualCanonicalModuleAtlasLine F
private abbrev u := (F x).toOriginal
private abbrev v := Spec.map a ≫ u F x
private abbrev A := (F x).ring

set_option maxRecDepth 2450 in
set_option maxHeartbeats 2750000 in
-- Use the actual original ring map and original subopen restriction of the differential section.
/-- Pulling the section of an original affine derivative to an
actual affine refinement gives exactly its original fundamental
vector with scalar coefficient one. -/
theorem actualCanonicalModuleAtlasLine_affineFrameTensorIso_adjoint_originalDerivative
    {V : X.Opens} (hAff : IsAffineOpen V) (hV : V ≤ O F x) (e : (v F x a) ⁻¹ᵁ V = ⊤)
    (b : A F x) :
    let := (F x).ground
    let L := (F x).line
    let P := ModuleCat.of T (T ⊗[A F x] L.coefficientModule)
    let N := tilde (R := CommRingCat.of T) P
    let d := (Scheme.Modules.pullbackPushforwardAdjunction (v F x a)).homEquiv (M F) N
      (actualCanonicalModuleAtlasLine_affineFrameTensorIso F x a ha).hom
    let hU := (F x).originalOpen_isAffine
    let s := (F x).fromAffineOpen hU le_rfl
    let bV := X.presheaf.map (homOfLE hV).op ((Spec.preimage s) b)
    let t := actualCanonicalModuleAtlasLine_affineDerivative F hAff hV bV
    affinePushforwardAdjointTop (v F x a) d e t =
      (tilde.isoTop (R := CommRingCat.of T) P).hom
        ((1 : T) ⊗ₜ[A F x] L.fundamental (D K (A F x) b)) := by
  let := (F x).ground
  let L := (F x).line
  let B := A F x
  let P := ModuleCat.of T (T ⊗[B] L.coefficientModule)
  let N := tilde (R := CommRingCat.of T) P
  let w := v F x a
  let E := actualCanonicalModuleAtlasLine_affineFrameTensorIso F x a ha
  let ad := Scheme.Modules.pullbackPushforwardAdjunction w
  let d := ad.homEquiv (M F) N E.hom
  let hU := (F x).originalOpen_isAffine
  let s := (F x).fromAffineOpen hU le_rfl
  let b₀ := (Spec.preimage s) b
  let bV := X.presheaf.map (homOfLE hV).op b₀
  let t₀ := actualCanonicalModuleAtlasLine_affineDerivative F hU le_rfl b₀
  let t := actualCanonicalModuleAtlasLine_affineDerivative F hAff hV bV
  let h := (u F x).preimage_opensRange
  let eO : w ⁻¹ᵁ O F x = ⊤ := congrArg (fun W ↦ (Spec.map a) ⁻¹ᵁ W) h
  have ht : t = (M F).presheaf.map (homOfLE hV).op t₀ := by
    exact (actualCanonicalModuleAtlasLine_affineDerivative_restrict F hU hAff hV
      (show O F x ≤ O F x from le_rfl) b₀).symm
  change affinePushforwardAdjointTop w d e t =
    (tilde.isoTop (R := CommRingCat.of T) P).hom ((1 : T) ⊗ₜ[B] L.fundamental (D K B b))
  rw [ht, affinePushforwardAdjointTop_restrict w d hV eO e t₀]
  let h₁ := actualCanonicalModuleAtlasLine_affineFrameIso_adjoint_fullChart_derivative F x b
  let q := affineTargetSectionMap (u F x) h
    (actualCanonicalModuleAtlasLine_sectionFrame F (show O F x ≤ O F x from le_rfl) t₀)
  have hq : (F x).frame q = L.fundamental (D K B b) := by
    have hI := ConcreteCategory.bijective_of_isIso (tilde.isoTop (R := B) L.coefficientModule).hom
    apply hI.injective
    have h₂ := actualCanonicalModuleAtlasLine_affineFrameIso_adjoint_fullChart F x t₀
    exact h₂.symm.trans h₁
  have h₃ := actualCanonicalModuleAtlasLine_affineFrameTensorIso_adjoint_fullChart F x a ha t₀
  change affinePushforwardAdjointTop w d eO t₀ =
    (tilde.isoTop (R := CommRingCat.of T) P).hom ((1 : T) ⊗ₜ[B] (F x).frame q) at h₃
  rw [hq] at h₃
  exact h₃

end WP.AlgebraicGeometry.MarkedCurves
