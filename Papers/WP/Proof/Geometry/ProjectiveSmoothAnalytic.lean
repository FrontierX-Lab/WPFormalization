import Papers.WP.Proof.Geometry.OpenSubsetAnalytic
import Papers.WP.Proof.Geometry.OnePointComplexAtlas

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open OnePoint Set Topology IsManifold Filter
open scoped Manifold ContDiff Topology

def firstProjective (p : Total) : PLine := p.val.2.1

theorem firstProjective_in_coordinates (i : Fin 3) :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω (firstProjective ∘ parametrization i) := by
  fin_cases i
  · exact coe_complex_analytic.comp contDiff_fst.contMDiff
  · exact (pointPatch_analytic true).comp contDiff_snd.contMDiff
  · exact coe_complex_analytic.comp (contDiff_fst.mul contDiff_snd).contMDiff

theorem firstProjective_analytic : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω firstProjective := by
  intro p
  obtain ⟨i, hi⟩ := exists_totalChart p
  have hc := contMDiffAt_of_mem_maximalAtlas (totalChart_mem_maximalAtlas i) hi
  have hg := ((firstProjective_in_coordinates i) (totalChart i p)).comp p hc
  apply hg.congr_of_eventuallyEq
  filter_upwards [(totalChart i).open_source.mem_nhds hi] with q hq
  exact congrArg firstProjective ((totalChart i).left_inv hq).symm

theorem smoothTrivialization_analytic :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω smoothTrivialization :=
  smoothProjection_analytic.prodMk (firstProjective_analytic.comp smoothPatch_val_analytic)

theorem smoothInverse_finite (u : SmoothBase) (x : ℂ) :
    (smoothTrivialization.symm (u, (x : PLine))).val = rightInfinity (u.val, x/u.val) := by
  let p : SmoothPatch := ⟨rightInfinity (u.val, x/u.val), u.property⟩
  have hp : smoothTrivialization p = (u, (x : PLine)) := by
    apply Prod.ext
    · rfl
    change ((u.val * (x/u.val) : ℂ) : PLine) = (x : PLine)
    congr 1
    field_simp [u.property.1]
  exact congrArg (fun q : SmoothPatch => q.val)
    ((congrArg smoothTrivialization.symm hp).symm.trans (smoothTrivialization.symm_apply_apply p))

theorem smoothInverse_inverse (u : SmoothBase) (w : ℂ) :
    (smoothTrivialization.symm (u, pointPatch true w)).val = leftInfinity (u.val, w) := by
  let p : SmoothPatch := ⟨leftInfinity (u.val, w), u.property⟩
  have hp : smoothTrivialization p = (u, pointPatch true w) := rfl
  exact congrArg (fun q : SmoothPatch => q.val)
    ((congrArg smoothTrivialization.symm hp).symm.trans (smoothTrivialization.symm_apply_apply p))

/-- The actual joint inverse is analytic at finite and infinite moving points. -/
theorem smoothTrivialization_symm_analytic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, ℂ × ℂ) ω smoothTrivialization.symm := by
  apply (AnalyticOpen.contMDiff_intoOpen_model_iff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, ℂ × ℂ)
    smoothPatchOpen smoothTrivialization.symm ω).mp
  intro z
  obtain ⟨i, hi⟩ := exists_lineChart z.2
  have hu : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω (fun q : CommonSmooth => q.1.val) z :=
    (smoothBase_val_analytic.comp contMDiff_fst) z
  have hx : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω (fun q : CommonSmooth => lineChart i q.2) z :=
    (contMDiffAt_of_mem_maximalAtlas (lineChart_mem_maximalAtlas i) hi).comp z contMDiffAt_snd
  have hn : {q : CommonSmooth | q.2 ∈ (lineChart i).source} ∈ 𝓝 z :=
    continuous_snd.continuousAt.preimage_mem_nhds ((lineChart i).open_source.mem_nhds hi)
  cases i
  · have hp' := (contMDiffAt_prod_module_iff (fun q : CommonSmooth =>
        (lineChart false q.2, q.1.val))).mpr ⟨hx, hu⟩
    have hd : ContDiffAt ℂ ω (fun p : ℂ × ℂ => p.1 / p.2)
        (lineChart false z.2, z.1.val) := contDiffAt_fst.div contDiffAt_snd z.1.property.1
    have hquot : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω
        (fun q : CommonSmooth => lineChart false q.2 / q.1.val) z := hd.contMDiffAt.comp z hp'
    have hp := (contMDiffAt_prod_module_iff (fun q : CommonSmooth =>
        (q.1.val, lineChart false q.2 / q.1.val))).mpr ⟨hu, hquot⟩
    have ha := (parametrization_analytic 2 _).comp z hp
    apply ha.congr_of_eventuallyEq
    filter_upwards [hn] with q hq
    change (smoothTrivialization.symm q).val = rightInfinity (q.1.val, lineChart false q.2 / q.1.val)
    have he : ((lineChart false q.2 : ℂ) : PLine) = q.2 := (lineChart false).left_inv hq
    have hqp : q = (q.1, ((lineChart false q.2 : ℂ) : PLine)) := Prod.ext rfl he.symm
    calc
      _ = (smoothTrivialization.symm (q.1, ((lineChart false q.2 : ℂ) : PLine))).val :=
        congrArg (fun w : CommonSmooth => (smoothTrivialization.symm w).val) hqp
      _ = _ := smoothInverse_finite q.1 _
  · have hp := (contMDiffAt_prod_module_iff (fun q : CommonSmooth =>
        (q.1.val, lineChart true q.2))).mpr ⟨hu, hx⟩
    have ha := (parametrization_analytic 1 _).comp z hp
    apply ha.congr_of_eventuallyEq
    filter_upwards [hn] with q hq
    change (smoothTrivialization.symm q).val = leftInfinity (q.1.val, lineChart true q.2)
    have he : pointPatch true (lineChart true q.2) = q.2 := (lineChart true).left_inv hq
    have hqp : q = (q.1, pointPatch true (lineChart true q.2)) := Prod.ext rfl he.symm
    calc
      _ = (smoothTrivialization.symm (q.1, pointPatch true (lineChart true q.2))).val :=
        congrArg (fun w : CommonSmooth => (smoothTrivialization.symm w).val) hqp
      _ = _ := smoothInverse_inverse q.1 _

end WP.Geometry.ProjectiveNodal
