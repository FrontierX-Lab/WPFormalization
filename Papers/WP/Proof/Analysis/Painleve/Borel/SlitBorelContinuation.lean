import Papers.WP.Proof.Analysis.Painleve.Borel.SlitPatchConstruction
import Papers.WP.Proof.Analysis.Painleve.Borel.NativeVolterraUniqueness

/-! A single actual analytic continuation of the native Borel germ on the exact
original slit. The ray bounds and singularity shape are separate obligations. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter Metric
open scoped Topology
open WP.External.PainleveAnalytic

lemma nativeVolterra_eqOn_intersection {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hUc : Convex ℝ U) (hVc : Convex ℝ V) (hU0 : (0:ℂ)∈U) (hV0 : (0:ℂ)∈V)
    {f g : ℂ→ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g V)
    (hfe : ∀ z∈U, f z=nativeVolterraRhs f z)
    (hge : ∀ z∈V, g z=nativeVolterraRhs g z) : EqOn f g (U∩V) := by
  have hfl : ∀ᶠ z in 𝓝 (0:ℂ), f z=nativeVolterraRhs f z := by
    filter_upwards [hU.mem_nhds hU0] with z hz
    exact hfe z hz
  have hgl : ∀ᶠ z in 𝓝 (0:ℂ), g z=nativeVolterraRhs g z := by
    filter_upwards [hV.mem_nhds hV0] with z hz
    exact hge z hz
  have he := nativeVolterra_solution_eventuallyEq (hf 0 hU0) (hg 0 hV0) hfl hgl
  exact (hf.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hg.mono inter_subset_right) (hUc.inter hVc).isPreconnected ⟨hU0,hV0⟩ he

lemma slitPatch_overlap (p q : borelSlit) :
    EqOn (slitPatchFunction p) (slitPatchFunction q)
      (interior (slitPatchSet p)∩interior (slitPatchSet q)) := by
  rcases slitPatch_spec p with ⟨_,hpv,hp0,_,_,_,hpa,hpe⟩
  rcases slitPatch_spec q with ⟨_,hqv,hq0,_,_,_,hqa,hqe⟩
  exact nativeVolterra_eqOn_intersection isOpen_interior isOpen_interior hpv.interior hqv.interior
    hp0 hq0 hpa hqa (fun z hz => hpe z (interior_subset hz))
    (fun z hz => hqe z (interior_subset hz))

/-- Actual glued continuation, selected from the proved compact-domain solutions. -/
def slitBorelH (z : ℂ) : ℂ := by
  classical
  exact if hz : z∈borelSlit then slitPatchFunction ⟨z,hz⟩ z else 0

lemma slitBorelH_eq_patch (p : borelSlit) {z : ℂ} (hz : z∈interior (slitPatchSet p)) :
    slitBorelH z=slitPatchFunction p z := by
  classical
  have hzs : z∈borelSlit := (slitPatch_spec p).2.2.2.2.1 (interior_subset hz)
  rw [slitBorelH, dite_eq_left hzs]
  exact slitPatch_overlap ⟨z,hzs⟩ p
    ⟨(slitPatch_spec ⟨z,hzs⟩).2.2.2.1, hz⟩

/-- The exact original CCH slit analyticity property, on the actual continuation.
This does not assert the remaining fields of CCHData. -/
theorem slitBorelH_analytic : AnalyticOnNhd ℂ slitBorelH borelSlit := by
  intro p hp
  let q : borelSlit := ⟨p,hp⟩
  have hqp : p∈interior (slitPatchSet q) := (slitPatch_spec q).2.2.2.1
  have hqa := (slitPatch_spec q).2.2.2.2.2.2.1 p hqp
  apply hqa.congr
  filter_upwards [isOpen_interior.mem_nhds hqp] with z hz
  exact (slitBorelH_eq_patch q hz).symm

lemma slitBorelH_eq_H {p : ℂ} (hp : ‖p‖<1) : slitBorelH p=H p := by
  have hps : p∈borelSlit := unit_ball_subset_borelSlit (by simpa using hp)
  let q : borelSlit := ⟨p,hps⟩
  rcases slitPatch_spec q with ⟨_,hcv,h0,hpK,_,_,hfa,hfe⟩
  have he := nativeVolterra_eqOn_intersection isOpen_interior isOpen_ball hcv.interior
    (convex_ball (0:ℂ) 1) h0 (by simp) hfa H_analytic
    (fun z hz => hfe z (interior_subset hz))
    (fun z hz => H_nativeVolterra_equation (by simpa using hz))
  exact (slitBorelH_eq_patch q hpK).trans (he ⟨hpK,by simpa using hp⟩)

/-- The same actual native Volterra equation holds throughout the slit. -/
theorem slitBorelH_nativeVolterra_equation {p : ℂ} (hp : p∈borelSlit) :
    slitBorelH p=nativeVolterraRhs slitBorelH p := by
  let q : borelSlit := ⟨p,hp⟩
  rcases slitPatch_spec q with ⟨_,hcv,h0,hpK,_,_,_,hfe⟩
  have he : EqOn slitBorelH (slitPatchFunction q) (interior (slitPatchSet q)) :=
    fun _ hz => slitBorelH_eq_patch q hz
  calc
    _ = slitPatchFunction q p := he hpK
    _ = nativeVolterraRhs (slitPatchFunction q) p := hfe p (interior_subset hpK)
    _ = nativeVolterraRhs slitBorelH p :=
      (nativeVolterraRhs_congrOn hcv.interior h0 he hpK).symm

lemma slitBorelH_eventuallyEq_H : slitBorelH =ᶠ[𝓝 (0:ℂ)] H := by
  filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with p hp
  exact slitBorelH_eq_H (by simpa using hp)

lemma slitBorelH_coefficient (n : ℕ) : WP.coeff slitBorelH n=(coefficient n:ℂ) := by
  rw [WP.coeff, slitBorelH_eventuallyEq_H.iteratedDeriv_eq]
  exact H_coefficient n

end WP.Analysis.PainleveBorel
