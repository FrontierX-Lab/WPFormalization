import Papers.WP.Proof.Analysis.CuspPointH1.Definitions
import Papers.WP.Proof.Geometry.ActualWeakGradient.WeakGradientUnique

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspPointH1.Rebase
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open Set MeasureTheory

lemma unitDisk_open:IsOpen unitDisk:=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

lemma puncturedUnitDisk_open:IsOpen puncturedUnitDisk:=
  unitDisk_open.sdiff isClosed_singleton

/-- The original volume measure, not an arbitrary cap law, ignores the
single new center. Equality includes ALL measurable/nonnull test domains. -/
lemma punctured_restrict_eq:(volume:Measure Plane).restrict puncturedUnitDisk=
    volume.restrict unitDisk:=
  Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton (0:Plane)))

lemma unit_gradient_restrict {f gx gy:Plane→ℂ} (h:WeakGradientOn unitDisk f gx gy):
    WeakGradientOn puncturedUnitDisk f gx gy:=by
  refine ⟨h.1.mono_set sdiff_subset,h.2.1.mono_set sdiff_subset,h.2.2.1.mono_set sdiff_subset,?_⟩
  intro phi hphi hc hs
  have hh:=h.2.2.2 phi hphi hc (hs.trans sdiff_subset)
  simpa only [punctured_restrict_eq] using hh

/-- The previously proved genuine weak-gradient uniqueness lets the OLD
coordinate derivatives be retained, not replaced by arbitrary new DATA. -/
lemma unit_gradient_congr {f gx gy gx' gy':Plane→ℂ}
    (h:WeakGradientOn unitDisk f gx' gy')
    (hx:gx=ᵐ[volume.restrict unitDisk]gx') (hy:gy=ᵐ[volume.restrict unitDisk]gy'):
    WeakGradientOn unitDisk f gx gy:=by
  refine ⟨h.1,LocallyIntegrableOn.congr hx.symm h.2.1,
    LocallyIntegrableOn.congr hy.symm h.2.2.1,?_⟩
  intro phi hphi hc hs
  have hxint:(∫p in unitDisk,gx p*(phi p:ℂ))=∫p in unitDisk,gx' p*(phi p:ℂ):=by
    apply integral_congr_ae
    filter_upwards [hx] with p hp
    rw [hp]
  have hyint:(∫p in unitDisk,gy p*(phi p:ℂ))=∫p in unitDisk,gy' p*(phi p:ℂ):=by
    apply integral_congr_ae
    filter_upwards [hy] with p hp
    rw [hp]
  rw [hxint,hyint]
  exact h.2.2.2 phi hphi hc hs

end WP.V5.Spectral.CuspPointH1.Rebase
