import Papers.WP.Proof.Geometry.HyperbolicWholeLoopSeparation
import Papers.WP.Proof.Topology.Crosscut.UnitDiskCrossing
import Papers.WP.Proof.Topology.LineDisk.ArbitraryEndpointCurve

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Filter

namespace WP.Geometry.HyperbolicBoundary

open WP.Geometry.HyperbolicModel.Axial Classification
open WP.Topology.LineDiskCompactification WP.Topology.DiskCrosscut

/-- Alternating actual ideal endpoints force an intersection of the actual
whole lifted curves. Only the first original lift must be injective. -/
theorem periodic_curves_cross (A B : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (hB : 2 < |Matrix.trace B.val|)
    (G H : C(ℝ, ℍ)) (hG : ∀ t, G (t + 1) = A • G t)
    (hH : ∀ t, H (t + 1) = B • H t) (hGi : Function.Injective G)
    (P : SL(2, ℝ)) (halt : (axisCurve P 0).im * (axisCurve P 1).im < 0) :
    ∃ s t : ℝ, normalizedCurve A hA G s = P • normalizedCurve B hB H t := by
  let g := periodicDiskCurve A hA G 1
  let h := periodicDiskCurve B hB H P
  have gbot : Tendsto g atBot (𝓝 (-1 : ℂ)) := by
    simpa only [axisCurve_identity, show ((0 : unitInterval) : ℝ) = 0 from rfl,
      mul_zero, Complex.ofReal_zero, zero_sub] using periodicDiskCurve_atBot A hA G 1 hG
  have gtop : Tendsto g atTop (𝓝 (1 : ℂ)) := by
    have h := periodicDiskCurve_atTop A hA G 1 hG
    norm_num [axisCurve_identity] at h
    exact h
  obtain ⟨a, hai, ha0, ha1, haint, harange⟩ := exists_closedDiskCurve g
    (periodicDiskCurve_norm_lt_one A hA G 1) gbot gtop
    (periodicDiskCurve_injective A hA G 1 hGi)
  obtain ⟨b, hb0, hb1, hbint, hbrange⟩ := exists_closedDiskCurveBetween h
    (axisCurve P 0) (axisCurve P 1)
    (axisCurve_norm_eq_one_of_endpoint P 0 (Or.inl rfl))
    (axisCurve_norm_eq_one_of_endpoint P 1 (Or.inr rfl))
    (periodicDiskCurve_norm_lt_one B hB H P)
    (periodicDiskCurve_atBot B hB H P hH) (periodicDiskCurve_atTop B hB H P hH)
  obtain ⟨s, hs, t, ht, he⟩ := closedUnitDisk_crossing a b hai ha0 ha1 haint hbint
    (by rw [mem_sphere, dist_zero_right, hb0]; exact axisCurve_norm_eq_one_of_endpoint P 0 (Or.inl rfl))
    (by rw [mem_sphere, dist_zero_right, hb1]; exact axisCurve_norm_eq_one_of_endpoint P 1 (Or.inr rfl))
    (by rw [hb0, hb1]; exact halt)
  have ha : (a s).val ∈ Set.range g := harange ▸ ⟨s, hs, rfl⟩
  have hb : (b t).val ∈ Set.range h := hbrange ▸ ⟨t, ht, rfl⟩
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨u, v, ?_⟩
  apply cayleyHomeomorph.injective
  apply Subtype.ext
  have heq : g u = h v := hu.trans ((congrArg Subtype.val he).trans hv.symm)
  change cayley (normalizedCurve A hA G u) = cayley (P • normalizedCurve B hB H v)
  simpa only [g, h, periodicDiskCurve, ContinuousMap.coe_mk, one_smul] using heq

end WP.Geometry.HyperbolicBoundary
