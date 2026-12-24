import Papers.WP.Proof.Geometry.ActualFilledFunctionCoordinates.NormalizedH1
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedWeakCoordinateChange
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Complex.Determinant

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.StockWeakSimilarity
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.CuspPointH1 WP.V5.Spectral.FilledFunction
open Set MeasureTheory
open scoped ENNReal _root_.Topology

/-- Multiplication in the actual positive complex stock coordinate,
transported through the ORIGINAL real product coordinates. -/
def similarity (a:ℂ) (ha:a≠0) : Plane ≃L[ℝ] Plane :=
  (Complex.equivRealProdCLM.symm.trans
    ((LinearEquiv.smulOfNeZero ℂ ℂ a ha).restrictScalars ℝ).toContinuousLinearEquiv).trans
    Complex.equivRealProdCLM

lemma similarity_complex (a:ℂ) (ha:a≠0) (p:Plane) :
    Complex.measurableEquivRealProd.symm (similarity a ha p)=
      a*Complex.measurableEquivRealProd.symm p := by
  change Complex.equivRealProdCLM.symm
    (Complex.equivRealProdCLM (a*Complex.equivRealProdCLM.symm p)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- This is the actual Euclidean disk as a plane set, not a max-norm ball. -/
def stockDomain (a:ℂ) : Set Plane :=
  {p|‖Complex.measurableEquivRealProd.symm p‖<‖a‖}

lemma stockDomain_open (a:ℂ) : IsOpen (stockDomain a) :=
  isOpen_lt (continuous_norm.comp Complex.equivRealProdCLM.symm.continuous) continuous_const

lemma similarity_maps (a:ℂ) (ha:a≠0) : MapsTo (similarity a ha) unitDisk (stockDomain a) := by
  intro p hp
  change ‖Complex.measurableEquivRealProd.symm (similarity a ha p)‖<‖a‖
  rw [similarity_complex,norm_mul]
  simpa only [mul_one] using mul_lt_mul_of_pos_left (unitDisk_complex_norm p hp) (norm_pos_iff.mpr ha)

lemma similarity_inverse_maps (a:ℂ) (ha:a≠0) :
    MapsTo (similarity a ha).symm (stockDomain a) unitDisk := by
  intro p hp
  have he := similarity_complex a ha ((similarity a ha).symm p)
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  have hn : ‖Complex.measurableEquivRealProd.symm ((similarity a ha).symm p)‖<1 := by
    have h := hp
    change ‖Complex.measurableEquivRealProd.symm p‖<‖a‖ at h
    rw [he,norm_mul] at h
    exact (mul_lt_mul_iff_right₀ (norm_pos_iff.mpr ha)).mp (by simpa only [mul_one,mul_comm] using h)
  have hsq : ‖Complex.measurableEquivRealProd.symm ((similarity a ha).symm p)‖^2<1 := by
    nlinarith [norm_nonneg (Complex.measurableEquivRealProd.symm ((similarity a ha).symm p))]
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hsq
  change ((similarity a ha).symm p).1^2+((similarity a ha).symm p).2^2<1
  simpa only [Complex.measurableEquivRealProd_symm_apply,pow_two] using hsq

/-- The existing approved generic weak derivative rule is applied only
after constructing this actual linear equivalence and ALL normal domain,
C1, range and two inverse obligations. No physical energy is assumed. -/
theorem actual_similarity_weak_gradient (a:ℂ) (ha:a≠0) (f gx gy:Plane→ℂ)
    (hf:WeakGradientOn unitDisk f gx gy) :
    WeakGradientOn (stockDomain a) (f ∘ (similarity a ha).symm)
      (fun p => ((similarity a ha).symm (1,0)).1 • gx ((similarity a ha).symm p)+
        ((similarity a ha).symm (1,0)).2 • gy ((similarity a ha).symm p))
      (fun p => ((similarity a ha).symm (0,1)).1 • gx ((similarity a ha).symm p)+
        ((similarity a ha).symm (0,1)).2 • gy ((similarity a ha).symm p)) := by
  have h := ApprovedClassical.weak_coordinate_change unitDisk (stockDomain a)
    WP.V5.Spectral.CuspPointH1.Rebase.unitDisk_open (stockDomain_open a)
    (similarity a ha) (similarity a ha).symm
    (similarity a ha).contDiff.contDiffOn (similarity a ha).symm.contDiff.contDiffOn
    (similarity_maps a ha) (similarity_inverse_maps a ha)
    (fun _ _ => (similarity a ha).symm_apply_apply _) (fun _ _ => (similarity a ha).apply_symm_apply _)
    f gx gy hf
  simp only [ContinuousLinearEquiv.fderiv] at h
  exact h
end WP.V5.Spectral.StockWeakSimilarity
