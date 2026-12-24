import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Group.Continuity

noncomputable section
open Set Metric Filter _root_.Topology

namespace WP.Topology.PrescribedSphereExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def nonzeroPoint (x : E) (hx : x ≠ 0) : ({0}ᶜ : Set E) :=
  ⟨x, by simpa only [mem_compl_iff, mem_singleton_iff] using hx⟩

/-- The supplied sphere map acts only on direction, retaining the actual radius. -/
def puncturedReparam (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    ({0}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set E) :=
  (homeomorphUnitSphereProd E).trans
    ((h.prodCongr (Homeomorph.refl _)).trans (homeomorphUnitSphereProd E).symm)

/-- Extend the actual punctured-space map at the origin, without changing the norm. -/
def radialMap (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) (x : E) : E :=
  by
    classical
    exact if hx : x = 0 then 0 else puncturedReparam h (nonzeroPoint x hx)

lemma radialMap_zero (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    radialMap h 0 = 0 := by simp only [radialMap, dite_true]

lemma radialMap_of_ne_zero (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    {x : E} (hx : x ≠ 0) : radialMap h x = puncturedReparam h (nonzeroPoint x hx) := by
  simp only [radialMap, dite_eq_right hx]

lemma norm_radialMap (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) (x : E) :
    ‖radialMap h x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    rw [radialMap_zero]
  · rw [radialMap_of_ne_zero h hx]
    change ‖((homeomorphUnitSphereProd E).symm
      (h ((homeomorphUnitSphereProd E) (nonzeroPoint x hx)).1,
        ((homeomorphUnitSphereProd E) (nonzeroPoint x hx)).2)).val‖ = ‖x‖
    rw [homeomorphUnitSphereProd_symm_apply_coe, norm_smul]
    rw [mem_sphere_zero_iff_norm.mp (h _).property]
    simp only [homeomorphUnitSphereProd_apply_snd_coe, nonzeroPoint, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg x), mul_one]

lemma radialMap_ne_zero (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    {x : E} (hx : x ≠ 0) : radialMap h x ≠ 0 := by
  intro he
  have hn := norm_radialMap h x
  rw [he, norm_zero] at hn
  exact hx (norm_eq_zero.mp hn.symm)

lemma continuous_radialMap (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    Continuous (radialMap h) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt, radialMap_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_radialMap, ContinuousAt, norm_zero] using
      (continuous_norm.continuousAt (x := (0 : E)))
  · have hc : ContinuousOn (radialMap h) ({0}ᶜ : Set E) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact (continuous_subtype_val.comp (puncturedReparam h).continuous).congr
        (fun z => (radialMap_of_ne_zero h
          (by simpa only [mem_compl_iff, mem_singleton_iff] using z.property)).symm)
    exact hc.continuousAt (isOpen_compl_singleton.mem_nhds hx)

lemma radialMap_symm_left (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) (x : E) :
    radialMap h.symm (radialMap h x) = x := by
  by_cases hx : x = 0
  · subst x
    rw [radialMap_zero, radialMap_zero]
  · have hy : nonzeroPoint (radialMap h x) (radialMap_ne_zero h hx) =
        puncturedReparam h (nonzeroPoint x hx) :=
      Subtype.ext (radialMap_of_ne_zero h hx)
    rw [radialMap_of_ne_zero h.symm (radialMap_ne_zero h hx), hy]
    exact congrArg Subtype.val ((puncturedReparam h).symm_apply_apply (nonzeroPoint x hx))

/-- A genuine ambient homeomorphism extending the given sphere map. -/
def radialHomeomorph (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) : E ≃ₜ E where
  toFun := radialMap h
  invFun := radialMap h.symm
  left_inv := radialMap_symm_left h
  right_inv := radialMap_symm_left h.symm
  continuous_toFun := continuous_radialMap h
  continuous_invFun := continuous_radialMap h.symm

lemma radialMap_sphere (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    (z : sphere (0 : E) 1) : radialMap h z = (h z).val := by
  have hn : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have hz : z.val ≠ 0 := by
    intro he
    rw [he, norm_zero] at hn
    norm_num at hn
  rw [radialMap_of_ne_zero h hz]
  have hd : ((homeomorphUnitSphereProd E) (nonzeroPoint z.val hz)).1 = z := by
    apply Subtype.ext
    simp only [homeomorphUnitSphereProd_apply_fst_coe, nonzeroPoint, hn, inv_one, one_smul]
  change (((homeomorphUnitSphereProd E).symm
    (h ((homeomorphUnitSphereProd E) (nonzeroPoint z.val hz)).1,
      ((homeomorphUnitSphereProd E) (nonzeroPoint z.val hz)).2)).val) = _
  rw [homeomorphUnitSphereProd_symm_apply_coe, hd]
  simp only [homeomorphUnitSphereProd_apply_snd_coe, nonzeroPoint, hn, one_smul]

/-- Restriction to the same normed closed unit disk, with its prescribed boundary values. -/
def closedBallExtension (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 :=
  (radialHomeomorph h).subtype (fun x => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    change ‖x‖ ≤ 1 ↔ ‖radialMap h x‖ ≤ 1
    rw [norm_radialMap])

lemma closedBallExtension_sphere (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    (z : sphere (0 : E) 1) :
    (closedBallExtension h ⟨z.val, sphere_subset_closedBall z.property⟩).val = (h z).val :=
  radialMap_sphere h z

end WP.Topology.PrescribedSphereExtension
