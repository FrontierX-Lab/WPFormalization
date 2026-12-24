import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Properties

/-! The actual nonempty affine frames form a cover over the literal affine ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) {ι : Type} (O : ι → X.Opens)

/-- The cover by the actual selected open subschemes. -/
def actualSchemeOpenCoverOfFrames (hO : iSup O = ⊤) : X.OpenCover :=
  Scheme.Cover.mkOfCovers ι (fun i => (O i).toScheme) (fun i => (O i).ι) (by
    intro x
    have hx : x ∈ iSup O := hO.symm ▸ Opens.mem_top x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨i, ⟨⟨x, hi⟩, rfl⟩⟩) (fun _ => inferInstance)

/-- The actual algebra on the chart is furnished by the original structural morphism. -/
abbrev actualAffineFrameGround (i : ι) : Algebra K Γ(X, O i) :=
  (affineGroundConstants q (O i)).hom.toAlgebra

/-- The original affine frame isomorphism agrees with the actual structural morphism. -/
theorem actualAffineFrameGround_over (i : ι) (hAffine : IsAffineOpen (O i)) :
    letI := actualAffineFrameGround q O i
    (O i).ι ≫ q = hAffine.isoSpec.hom ≫ Spec.algebraMap K Γ(X, O i) := by
  let := actualAffineFrameGround q O i
  let U := O i
  let c := affineGroundConstants q U
  let c₀ := affineGroundConstantsTop q
  let j := X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
  have hc : c₀ ≫ j = c := by
    have hTop : affineGroundConstants q ⊤ = c₀ :=
      congrArg ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ ·) q.appLE_eq_app
    change c₀ ≫ j = c
    rw [← hTop]
    exact affineGroundConstants_restrict q (show U ≤ ⊤ from le_top)
  change U.ι ≫ q = U.toSpecΓ ≫ Spec.map c
  rw [← hc, Spec.map_comp, ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top]
  rw [Category.assoc]
  congr 1
  change q = X.toSpecΓ ≫
    Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ q.appTop)
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- The sections of each actual nonempty affine frame of an integral scheme are a domain. -/
theorem actualIntegralAffineFrame_isDomain [IsIntegral X] (i : ι) (h : Nonempty (O i)) :
    IsDomain Γ(X, O i) := by
  let : Nonempty (O i) := h
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
