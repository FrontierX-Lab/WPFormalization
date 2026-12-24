import Papers.WP.Proof.AlgebraicGeometry.ActualValuationResidueFreeCokernel
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatMarkedTwoOpenConnected
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleTwoOpenCechCokernelBaseChange

/-! A finite pencil gives a two-affine cover with free first Čech quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection

open IsLocalRing

open Opposite TopologicalSpace TensorProduct Polynomial
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus


open WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

abbrev HOne {V : Type} [CommRing V] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of V))
    (U : Bool → X.Opens) := (sheaf q).obj.obj (op (U false ⊓ U true)) ⧸
      (actualTwoOpenDifference (sheaf q) U).range

abbrev unit (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf

theorem unit_qc (X : Scheme.{0}) : (unit X).IsQuasicoherent := by
  let E : SheafOfModules.free (R := X.ringCatSheaf) PUnit ≅ unit X :=
    coproductUniqueIso (fun _ : PUnit ↦ unit X)
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso E inferInstance

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [PerfectField (ResidueField V)] {X : Scheme.{0}}

theorem free_cover {k : Type} [Field k] {ρ : Polynomial k →+* V}
    (q : X ⟶ Spec (CommRingCat.of V)) [IsProper q] [GeometricallyReduced q] [Flat q]
    [LocallyOfFinitePresentation q] (f : X ⟶ Line k V ρ) [IsFinite f] [Flat f]
    (hf : f ≫ toBase k V ρ = q) :
    ∃ U : Bool → X.Opens, iSup U = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧
      IsAffineOpen (U false ⊓ U true) ∧ Module.Free V (HOne q U) ∧ Module.Finite V (HOne q U) := by
  subst q
  let q := f ≫ toBase k V ρ
  let U := fun i => f ⁻¹ᵁ (polynomialChart k V ρ i).opensRange
  have hU : iSup U = ⊤ := f.iSup_preimage_eq_top (twoChartCover k V ρ).iSup_opensRange
  have ha (i : Bool) : IsAffineOpen (U i) :=
    (isAffineOpen_opensRange (polynomialChart k V ρ i)).preimage f
  have hw : IsAffineOpen (U false ⊓ U true) := by
    unfold U
    rw [← f.preimage_inf,← laurentOverlap_range]
    exact (isAffineOpen_opensRange (laurentOverlap ρ)).preimage f
  let : (unit X).IsQuasicoherent := unit_qc X
  let O (_ : PUnit) : X.Opens := ⊤
  have hO : iSup O = ⊤ := by simp [O]
  let : Module.Flat V ((sheaf q).obj.obj (op (U false ⊓ U true))) :=
    actualGroundAffineFramedModule_flat q (unit X) O (fun _ => Iso.refl _) hO _ hw
  let : Module.FinitePresentation V (HOne q U) :=
    pencil_presentation f (unit X) O (fun _ => Iso.refl _) hO
  let b := Spec.algebraMap V (ResidueField V)
  let : IsReduced (pullback q b) :=
    GeometricallyReduced.geometrically_isReduced b _ _ (IsPullback.of_hasPullback q b)
  exact ⟨U,hU,ha,hw,free_residue (IsPullback.of_hasPullback q b) U hU ha hw,inferInstance⟩
end WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection
