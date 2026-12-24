import Papers.WP.Proof.External.Classical.CuspPointWeakH1
import Papers.WP.Proof.Analysis.CuspPointH1.NullPoint

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspPointH1.Rebase
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open Set MeasureTheory
open scoped ENNReal

/-- OWN rebase: the licensed pure membership extension is combined with
actual weak-gradient uniqueness, retaining the ORIGINAL f/gx/gy data on
both domains. No new gradient field or desired energy equality is assumed. -/
theorem fixed_disk_original_gradients (f gx gy:Plane→ℂ)
    (hf:MemLp f 2 (volume.restrict puncturedUnitDisk))
    (hx:MemLp gx 2 (volume.restrict puncturedUnitDisk))
    (hy:MemLp gy 2 (volume.restrict puncturedUnitDisk))
    (hgrad:WeakGradientOn puncturedUnitDisk f gx gy):
    MemLp f 2 (volume.restrict unitDisk) ∧ MemLp gx 2 (volume.restrict unitDisk) ∧
      MemLp gy 2 (volume.restrict unitDisk) ∧ WeakGradientOn unitDisk f gx gy:=by
  obtain ⟨hfD,gx',gy',_hxD,_hyD,hgradD⟩:=
    WP.V5.Spectral.CuspPointH1.Classical.fixed_disk_point_removability f ⟨hf,gx,gy,hx,hy,hgrad⟩
  have heq:=weakGradientOn_unique puncturedUnitDisk_open hgrad (unit_gradient_restrict hgradD)
  rw [punctured_restrict_eq] at heq
  have hxo:MemLp gx 2 (volume.restrict unitDisk):=by
    simpa only [punctured_restrict_eq] using hx
  have hyo:MemLp gy 2 (volume.restrict unitDisk):=by
    simpa only [punctured_restrict_eq] using hy
  exact ⟨hfD,hxo,hyo,unit_gradient_congr hgradD heq.1 heq.2⟩

/-- ORIGINAL finite coordinate energy is literally preserved across the
single center. The witness supplied by the pure prior is not substituted
for the actual derivative data in this identity. -/
theorem fixed_disk_original_energy (f gx gy:Plane→ℂ)
    (hf:MemLp f 2 (volume.restrict puncturedUnitDisk))
    (hx:MemLp gx 2 (volume.restrict puncturedUnitDisk))
    (hy:MemLp gy 2 (volume.restrict puncturedUnitDisk))
    (hgrad:WeakGradientOn puncturedUnitDisk f gx gy):
    WeakGradientOn unitDisk f gx gy ∧
      (∫⁻p in unitDisk,ENNReal.ofReal (‖gx p‖^2+‖gy p‖^2))=
        ∫⁻p in puncturedUnitDisk,ENNReal.ofReal (‖gx p‖^2+‖gy p‖^2):=by
  refine ⟨(fixed_disk_original_gradients f gx gy hf hx hy hgrad).2.2.2,?_⟩
  rw [punctured_restrict_eq]

end WP.V5.Spectral.CuspPointH1.Rebase
