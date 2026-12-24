import Papers.WP.Proof.Geometry.ActualCuspDiskFunction.Energy
import Papers.WP.Proof.Geometry.ActualCuspDiskFunction.Mass
import Papers.WP.Proof.Analysis.CuspPointH1.Definitions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspH1Extension
open WP.V5.Spectral.CuspPointH1 WP.V5.Stage1.FermiCollar.ClassicalTargets
open Set MeasureTheory
open scoped _root_.Topology ENNReal

/-- The fixed real disk is the Euclidean COMPLEX disk, despite the
ambient real-product norm being the max norm. No norm is silently changed. -/
lemma complex_unit_preimage:
    Complex.measurableEquivRealProd.symm ⁻¹' {z:ℂ|‖z‖<1}=unitDisk:=by
  ext p
  change ‖Complex.measurableEquivRealProd.symm p‖<1↔p.1^2+p.2^2<1
  have hs:‖Complex.measurableEquivRealProd.symm p‖^2=p.1^2+p.2^2:=by
    simp only [Complex.sq_norm,Complex.normSq_apply,
      Complex.measurableEquivRealProd_symm_apply]
    ring
  have hn:=norm_nonneg (Complex.measurableEquivRealProd.symm p)
  constructor <;> intro h <;> nlinarith

lemma complex_puncture_preimage:
    Complex.measurableEquivRealProd.symm ⁻¹' {z:ℂ|z≠0 ∧ ‖z‖<1}=puncturedUnitDisk:=by
  ext p
  have hh:=Set.ext_iff.mp complex_unit_preimage p
  have hz:Complex.measurableEquivRealProd.symm p=0↔p=0:=by
    constructor
    · intro h
      have hp:=congrArg Complex.measurableEquivRealProd h
      change p=(0,0)
      simpa only [MeasurableEquiv.apply_symm_apply,Complex.measurableEquivRealProd_apply,
        Complex.zero_re,Complex.zero_im] using hp
    · rintro rfl
      rfl
  change (Complex.measurableEquivRealProd.symm p≠0 ∧
    ‖Complex.measurableEquivRealProd.symm p‖<1)↔p∈unitDisk ∧ p∉{0}
  have hn:Complex.measurableEquivRealProd.symm p≠0↔p≠0:=not_congr hz
  have hh':‖Complex.measurableEquivRealProd.symm p‖<1↔p∈unitDisk:=hh
  rw [hn,hh']
  simp only [mem_singleton_iff]
  exact and_comm

/-- Exact Lebesgue transport on the ORIGINAL fixed punctured disk. -/
theorem complex_puncture_measurePreserving:
    MeasurePreserving Complex.measurableEquivRealProd.symm
      (volume.restrict puncturedUnitDisk)
      (volume.restrict {z:ℂ|z≠0 ∧ ‖z‖<1}):=by
  refine ⟨Complex.measurableEquivRealProd.symm.measurable,?_⟩
  have hh:=Complex.measurableEquivRealProd.symm.measurableEmbedding.restrict_map
    (volume:Measure Plane) {z:ℂ|z≠0 ∧ ‖z‖<1}
  rw [Complex.volume_preserving_equiv_real_prod.symm.map_eq,complex_puncture_preimage] at hh
  exact hh.symm

end WP.V5.Spectral.CuspH1Extension
