import Papers.WP.Proof.Analysis.Painleve.FullNativeRealization
import Papers.WP.Proof.Analysis.Painleve.GIKMPolarCoordinate

noncomputable section
namespace WP.Analysis.PainleveGIKMActual
open Set Filter Complex PainleveBorel
open WP.External.PainleveAnalytic
open scoped Topology

lemma inversePolar_radius_tendsto :
    Tendsto (fun t : ℝ => PainleveRotatedNative.action*Real.rpow t (5/4:ℝ)) atTop atTop := by
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/4)).const_mul_atTop PainleveRotatedNative.action_pos

/-- The exact original wide k=0 GIKM sector is genuinely pole-free outside
a radius depending on its angular margin. Its width is 8π/5. -/
theorem baseSolution_sector_analytic (ε : ℝ) (hε : 0<ε) (hεpi : ε<4*Real.pi/5) :
    ∃R : ℝ,0<R ∧ AnalyticOnNhd ℂ baseSolution (gikmSector 0 ε R) := by
  obtain ⟨_C,T,_hC,_hT,hd⟩ := full_native_sector_decay (5*ε/4) (by positivity) (by linarith)
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (inversePolar_radius_tendsto.eventually (eventually_ge_atTop T))
  refine ⟨max R 1,lt_max_of_lt_right zero_lt_one,?_⟩
  rintro z ⟨t,φ,ht,hlo,hhi,rfl⟩
  have ht0 : 0<t := (lt_max_of_lt_right zero_lt_one).trans ht
  have hφlo : -6*Real.pi/5<φ := by norm_num at hlo; linarith
  have hφhi : φ<2*Real.pi/5 := by norm_num at hhi; linarith
  have hx : inversePolar t φ∈nativeLaplaceUnion 1 := by
    rw [inversePolar_eq_ray t φ ht0]
    apply (hd (PainleveRotatedNative.action*Real.rpow t (5/4:ℝ)) (5*φ/4)
      (hR t ((le_max_left _ _).trans ht.le)) ?_ ?_).1
    · norm_num at hlo
      linarith
    · norm_num at hhi
      linarith
  have ha := baseSolution_analytic_at_coordinate hx
  rwa [coordinate_inversePolar t φ ht0 hφlo hφhi] at ha

end WP.Analysis.PainleveGIKMActual
