import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates
import Papers.WP.Proof.Local.WeilPetersson.MarkedRepresentations

/-! The Alexander scaling of a global homeomorphism which is the identity
near a point. Both its forward and inverse evaluations are jointly
continuous at time zero because they are literally the identity locally. -/
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped UpperHalfPlane unitInterval

namespace WP.Topology.PlaneIsotopy

private def scale (s : ℝ) (hs : s ≠ 0) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun x := s • x
  invFun x := s⁻¹ • x
  left_inv x := inv_smul_smul₀ hs x
  right_inv x := smul_inv_smul₀ hs x
  continuous_toFun := (continuous_const : Continuous (fun _ : ℝ × ℝ => s)).smul continuous_id
  continuous_invFun := (continuous_const : Continuous (fun _ : ℝ × ℝ => (s⁻¹ : ℝ))).smul continuous_id

private def shrinking (f : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (t : I) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  if ht : t.val = 0 then Homeomorph.refl _ else
    (scale t.val ht).trans (f.trans (scale t.val ht).symm)

private theorem shrinking_apply_of_ne_zero (f : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (t : I) (x : ℝ × ℝ) (ht : t.val ≠ 0) :
    shrinking f t x = t.val⁻¹ • f (t.val • x) := by
  rw [shrinking,dite_eq_right ht]
  rfl

private theorem shrinking_symm (f : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (t : I) :
    (shrinking f t).symm = shrinking f.symm t := by
  by_cases h : t.val = 0
  · simp [shrinking,h]
  · simp only [shrinking,dite_eq_right h]
    rfl

private theorem continuous_shrinking (f : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (h : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), f x = x) :
    Continuous (fun p : I × (ℝ × ℝ) => shrinking f p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hScaled : Continuous (fun q : I × (ℝ × ℝ) => q.1.val • q.2) :=
    (continuous_subtype_val.comp continuous_fst).smul continuous_snd
  by_cases h0 : p.1.val = 0
  · have hE : ∀ᶠ q : I × (ℝ × ℝ) in 𝓝 p, f (q.1.val • q.2) = q.1.val • q.2 := by
      have hT : Tendsto (fun q : I × (ℝ × ℝ) => q.1.val • q.2) (𝓝 p) (𝓝 0) := by
        have hAt := hScaled.continuousAt (x := p)
        change Tendsto _ (𝓝 p) (𝓝 (p.1.val • p.2)) at hAt
        simpa only [h0,zero_smul] using hAt
      exact hT.eventually h
    have hAgree : (fun q : I × (ℝ × ℝ) => shrinking f q.1 q.2) =ᶠ[𝓝 p] Prod.snd := by
      filter_upwards [hE] with q hq
      by_cases hqq : q.1.val = 0
      · simp [shrinking,hqq]
      · rw [shrinking_apply_of_ne_zero _ _ _ hqq,hq,inv_smul_smul₀ hqq]
    exact (continuousAt_congr hAgree).mpr continuous_snd.continuousAt
  · have hNZ : ∀ᶠ q : I × (ℝ × ℝ) in 𝓝 p, q.1.val ≠ 0 :=
      (isOpen_ne.preimage (continuous_subtype_val.comp continuous_fst)).mem_nhds h0
    have hAgree : (fun q : I × (ℝ × ℝ) => shrinking f q.1 q.2) =ᶠ[𝓝 p]
        (fun q => q.1.val⁻¹ • f (q.1.val • q.2)) := by
      filter_upwards [hNZ] with q hq
      exact shrinking_apply_of_ne_zero f q.1 q.2 hq
    apply (continuousAt_congr hAgree).mpr
    exact (((continuous_subtype_val.comp continuous_fst).continuousAt).inv₀ h0).smul
      (f.continuous.continuousAt.comp hScaled.continuousAt)

/-- The actual hyperbolic plane homeomorphism is isotopic to the identity
if it fixes some neighborhood pointwise. No orientation input is needed
for this explicitly normalized germ. -/
theorem isotopicToIdentity_of_eventuallyEq (f : ℍ ≃ₜ ℍ) (x : ℍ)
    (h : ∀ᶠ y in 𝓝 x, f y = y) : WP.V5.Local.FN.IsotopicToIdentity f := by
  let P := WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates.planeCoordinates
  let E : ℍ ≃ₜ ℝ × ℝ := P.trans (Homeomorph.subRight (P x))
  have hE : E x = 0 := sub_self _
  have hE' : E.symm 0 = x := by rw [←hE,E.symm_apply_apply]
  let g := E.symm.trans (f.trans E)
  have hg : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), g y = y := by
    have h' : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), f (E.symm y) = E.symm y := by
      have hT : Tendsto E.symm (𝓝 (0 : ℝ × ℝ)) (𝓝 x) := by
        have hAt := E.symm.continuous.continuousAt (x := (0 : ℝ × ℝ))
        change Tendsto _ (𝓝 (0 : ℝ × ℝ)) (𝓝 (E.symm 0)) at hAt
        simpa only [hE'] using hAt
      exact hT.eventually h
    filter_upwards [h'] with y hy
    change E (f (E.symm y)) = y
    rw [hy,E.apply_symm_apply]
  have hginv : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), g.symm y = y := by
    filter_upwards [hg] with y hy
    exact g.injective ((g.apply_symm_apply y).trans hy.symm)
  let H (t : I) := E.trans ((shrinking g t).trans E.symm)
  refine ⟨H,?_,?_,?_,?_⟩
  · apply Homeomorph.ext
    intro y
    change E.symm (shrinking g 0 (E y)) = y
    rw [shrinking,dite_eq_left (show (0:I).val = 0 from rfl)]
    exact E.symm_apply_apply y
  · apply Homeomorph.ext
    intro y
    change E.symm (shrinking g 1 (E y)) = f y
    rw [shrinking_apply_of_ne_zero _ _ _ (by norm_num : (1 : ℝ) ≠ 0)]
    change E.symm ((1:ℝ)⁻¹ • g ((1:ℝ) • E y)) = f y
    simp only [inv_one,one_smul]
    change E.symm (E (f (E.symm (E y)))) = f y
    rw [E.symm_apply_apply,E.symm_apply_apply]
  · exact E.symm.continuous.comp ((continuous_shrinking g hg).comp
      (continuous_fst.prodMk (E.continuous.comp continuous_snd)))
  · have hf := E.symm.continuous.comp ((continuous_shrinking g.symm hginv).comp
      (continuous_fst.prodMk (E.continuous.comp continuous_snd)))
    convert hf using 1
    funext p
    change E.symm ((shrinking g p.1).symm (E p.2)) = E.symm (shrinking g.symm p.1 (E p.2))
    rw [shrinking_symm]

end WP.Topology.PlaneIsotopy
