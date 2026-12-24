import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicUniformNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleTwoOpenCechCokernelBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineLaurentDifference
import Mathlib.RingTheory.LocalRing.Module

/-! The uniform bound on field fibres kills the finite original pencil obstruction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.RelativeP1 TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [Algebra ℚ R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(X F, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev M (d : ℕ) := actualZariskiGluedLine (O F A) (fun i j => u F A i j ^ d)
private abbrev sheaf (d : ℕ) := (affineGroundModuleSheafFunctor (q F)).obj (M F A d)
private abbrev obstruction (d : ℕ) (U : Bool → (X F).Opens) :=
  (sheaf F A d).obj.obj (op (U false ⊓ U true)) ⧸ (actualTwoOpenDifference (sheaf F A d) U).range

private abbrev label (i : Fin 2) : Bool := decide (i = 1)

set_option maxHeartbeats 3300000 in
-- Use the actual original affine cover in both the cokernel and fibre comparisons.
/-- A finite original two-open obstruction vanishes in every logarithmic degree
at least two over the original rational affine base. -/
theorem actualStableLogarithmicTwoOpenDifference_surjective_ge_two
    (hRange : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d)
    (U : Bool → (X F).Opens) (hU : iSup U = ⊤) (hA : ∀ i, IsAffineOpen (U i))
    (hW : IsAffineOpen (U false ⊓ U true)) [Module.Finite R (obstruction F A d U)] :
    Function.Surjective (actualTwoOpenDifference (sheaf F A d) U) := by
  let Q := obstruction F A d U
  let _ : (M F A d).IsLocallyFree := actualZariskiLinePower_locallyFree (O F A) A.frame A.covers d
  have hSupport : Module.support R Q = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz => by
    let K := z.asIdeal.ResidueField
    let _ : Algebra ℚ K := ((algebraMap R K).comp (algebraMap ℚ R)).toAlgebra
    let _ : CharZero K := algebraRat.charZero K
    let b := Spec.algebraMap R K
    let G := cartesianStableFamily F b
    let B := actualStableLogarithmicFramesOfBaseChange F A b
    let a := pullback.fst (q F) b
    let p := pullback.snd (q F) b
    let H := IsPullback.of_hasPullback (q F) b
    let _ : IsAffineHom a := MorphismProperty.of_isPullback H.flip inferInstance
    let N := M G B d
    let _ : N.IsLocallyFree := actualZariskiLinePower_locallyFree (O G B) B.frame B.covers d
    let P (v : ∀ i j, Γ(G.prestable.curve, (a ⁻¹ᵁ O F A i) ⊓ (a ⁻¹ᵁ O F A j))) :=
      actualZariskiGluedLine (fun i => a ⁻¹ᵁ O F A i) (fun i j => v i j ^ d)
    let E : (Scheme.Modules.pullback a).obj (M F A d) ≅ N :=
      actualZariskiLinePower_pullbackIso (O F A) A.frame a A.covers d ≪≫
        eqToIso (congrArg P (actualStableLogarithmicFramesOfBaseChange_transition F A b).symm)
    let V := fun i => a ⁻¹ᵁ U i
    have hV : iSup V = ⊤ := a.iSup_preimage_eq_top hU
    have hC : (⨆ i : Fin 2, V (label i)) = ⊤ := by
      apply top_unique
      intro x hx
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hV.ge hx)
      cases i
      · exact Opens.mem_iSup.mpr ⟨0, hi⟩
      · exact Opens.mem_iSup.mpr ⟨1, hi⟩
    let C := (actualTwoOpenCechQuotientEquivH1 ((affineGroundModuleSheafFunctor p).obj N) V).trans
      (actualAffineModuleCechH1LinearEquivNative p N (fun i => V (label i))
        (fun i => (hA (label i)).preimage a) hC)
    let D := (actualGroundPullbackTwoOpenCokernelEquiv H (M F A d) N E.hom U hA hW).trans C
    have h₀ : Subsingleton (actualNativeAffineModuleCohomology p N 1) :=
      actualStableLogarithmicUniformNativeH1_zero_of_field G B hRange d hd
    have hQ : Subsingleton (K ⊗[R] Q) := ⟨fun x y => D.injective (h₀.elim _ _)⟩
    exact (not_nontrivial_iff_subsingleton.mpr hQ)
      ((Module.mem_support_iff_nontrivial_residueField_tensorProduct (M := Q) z).mp hz)
  exact LinearMap.range_eq_top.mp
    (Submodule.Quotient.subsingleton_iff.mp (Module.support_eq_empty_iff.mp hSupport))

set_option maxHeartbeats 1750000 in
-- The quotient is finite on the actual inverse images of the two pencil charts.
/-- The actual finite pencil has surjective two-chart difference from degree two. -/
theorem actualStableFinitePencil_twoOpenDifference_surjective_ge_two
    (hRange : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d)
    {ρ : Polynomial ℂ →+* R} (f : X F ⟶ Line ℂ R ρ) [IsFinite f]
    (hf : f ≫ toBase ℂ R ρ = q F) :
    Function.Surjective (actualTwoOpenDifference (sheaf F A d)
      (fun i => f ⁻¹ᵁ (polynomialChart ℂ R ρ i).opensRange)) := by
  let U := fun i => f ⁻¹ᵁ (polynomialChart ℂ R ρ i).opensRange
  have hU : iSup U = ⊤ := f.iSup_preimage_eq_top (twoChartCover ℂ R ρ).iSup_opensRange
  have hA (i : Bool) : IsAffineOpen (U i) :=
    (isAffineOpen_opensRange (polynomialChart ℂ R ρ i)).preimage f
  have hW : IsAffineOpen (U false ⊓ U true) := by
    unfold U
    rw [← f.preimage_inf, ← laurentOverlap_range]
    exact (isAffineOpen_opensRange (laurentOverlap ρ)).preimage f
  let _ : (M F A d).IsLocallyFree := actualZariskiLinePower_locallyFree (O F A) A.frame A.covers d
  let e := actualFramedLinePower_overFrame (actualStableCanonicalLogarithmicLine_arbitraryBase F)
    (O F A) A.frame d
  let _ : Module.Finite R (obstruction F A d U) := by
    unfold obstruction sheaf
    rw [← hf]
    exact actualFiniteRelativeProjectiveLine_framedModule_twoOpenDifference_finiteQuotient
      f (M F A d) (O F A) e A.covers
  exact actualStableLogarithmicTwoOpenDifference_surjective_ge_two F A hRange d hd U hU hA hW

end WP.AlgebraicGeometry.MarkedCurves
