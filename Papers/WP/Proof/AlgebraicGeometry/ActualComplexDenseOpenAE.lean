import Papers.WP.Proof.AlgebraicGeometry.ActualComplexEntireAENonzero
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDenseChartSequence

/-! A dense Zariski open has full measure in every analytic étale coordinate neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

open MeasureTheory

namespace Submersion

theorem parameter_ae {V : Set (Space d)} (ho : IsOpen V) (hv : V.Nonempty) :
    ∀ᵐ x : RealModel d, param (complexify d x) (IsLocalRing.closedPoint ℂ) ∈ V := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨_,⟨p,rfl⟩,hp,hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    ho x hx
  have hn : p ≠ 0 := by
    intro he
    subst p
    exact hp (Ideal.zero_mem _)
  let f := fun y : RealModel d => MvPolynomial.eval (complexify d y) p
  have ha : AnalyticOnNhd ℝ f Set.univ := by
    intro y _
    have he : AnalyticAt ℂ (fun z => MvPolynomial.eval z p) (complexify d y) := by
      clear hp hsub hn f
      induction p using MvPolynomial.induction_on with
      | C r =>
        simp only [MvPolynomial.eval_C]
        exact analyticAt_const
      | add p q hp hq =>
        simp only [map_add]
        exact hp.add hq
      | mul_X p i hp =>
        simp only [map_mul, MvPolynomial.eval_X]
        exact hp.mul ((ContinuousLinearMap.proj i : Model d →L[ℂ] ℂ).analyticAt _)
    exact (he.restrictScalars (𝕜 := ℝ)).comp ((complexify d).analyticAt _)
  obtain ⟨v,hv⟩ := (eval_dense hn).nonempty
  have hv' : f ((complexify d).symm v) ≠ 0 := by
    dsimp only [f]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hv
  filter_upwards [ae_nonzero ha hv'] with z hz
  apply hsub
  change MvPolynomial.eval (complexify d z) p ∉ IsLocalRing.maximalIdeal ℂ
  exact (IsLocalRing.notMem_maximalIdeal).mpr (isUnit_iff_ne_zero.mpr hz)

variable {X : Scheme.{0}}

private theorem finite_fibres [IsAffine X] (q : X ⟶ Space d) [Etale q] :
    LocallyQuasiFinite q := by
  let A := MvPolynomial (Fin d) ℂ
  let B := Γ(X, ⊤)
  let _ : Algebra A B := (Spec.preimage (X.isoSpec.inv ≫ q)).hom.toAlgebra
  have he : X.isoSpec.inv ≫ q = Spec.algebraMap A B := (Spec.map_preimage _).symm
  have ht : Etale (Spec.algebraMap A B) := by
    rw [← he]
    infer_instance
  let _ : Algebra.Etale A B := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp ht)
  have hq : LocallyQuasiFinite (Spec.algebraMap A B) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).mpr
      (RingHom.quasiFinite_algebraMap.mpr inferInstance)
  rw [← he] at hq
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @LocallyQuasiFinite)
    X.isoSpec.inv q).mp hq

theorem ae_open [IsAffine X] {p : X ⟶ k} (C : LocalChart p d)
    (U : X.Opens) (hU : Dense (U : Set X)) :
    ∀ᵐ x : RealModel d, complexify d x ∈ C.domain →
      C.point (complexify d x) (IsLocalRing.closedPoint ℂ) ∈ U := by
  let _ := C.etale
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian C.projection
  let _ : IsNoetherian X := ⟨⟩
  let _ := finite_fibres C.projection
  obtain ⟨V,ho,hv,he⟩ := open_under_dense C.projection U hU
  filter_upwards [parameter_ae ho ⟨_,hv⟩] with x hx hx'
  apply he
  change (C.point (complexify d x) ≫ C.projection) (IsLocalRing.closedPoint ℂ) ∈ V
  rw [C.section_eq _ hx']
  exact hx

end Submersion

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
