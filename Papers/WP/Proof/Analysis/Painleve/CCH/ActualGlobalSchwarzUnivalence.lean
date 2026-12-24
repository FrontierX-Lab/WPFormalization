import Papers.WP.Proof.Analysis.Painleve.CCH.ActualSchwarzClosedDiskMap
import Papers.WP.Proof.Topology.JordanDiskGlobalUnivalence

/-! The actual all-H Schwarz quotient, rather than a chosen Jordan filling,
is a homeomorphism onto the genuine bounded component of the original curve. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveGlobalUnivalence
open Complex Set Filter Metric
open PainleveGlobalPeriods PainleveUnboundedSchwarz PainleveSchwarzMiddle
open PainleveNativeElliptic PainleveOriginalSchwarz PainleveNote9FullDomain PainleveCardano
open WP.Geometry.HyperbolicBoundary WP.Topology.JordanDisk
open scoped _root_.Topology UpperHalfPlane

lemma inverseCayley_hasDerivAt {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt inverseCayley (2 * I / (1 - w) ^ 2) w := by
  have hn := one_sub_ne_zero_of_norm_lt_one w hw
  convert (((hasDerivAt_const w (1 : ℂ)).add (hasDerivAt_id w)).const_mul I).div
    ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)) hn using 1
  · rfl
  · dsimp
    field_simp [hn]
    ring

lemma inverseCayley_derivative_ne_zero {w : ℂ} (hw : ‖w‖ < 1) :
    2 * I / (1 - w) ^ 2 ≠ 0 :=
  div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
    (pow_ne_zero 2 (one_sub_ne_zero_of_norm_lt_one w hw))

lemma cayleySchwarz_localHomeomorph :
    IsLocalHomeomorphOn (fun w : ℂ => globalOriginalSchwarz (inverseCayley w))
      (ball (0 : ℂ) 1) := by
  intro w hw
  have hn : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
  have hp : inverseCayley w ∈ upperParameterDomain := inverseCayley_im_pos w hn
  have ha : AnalyticAt ℂ (fun v : ℂ => globalOriginalSchwarz (inverseCayley v)) w :=
    (globalOriginalSchwarz_analytic _ hp).comp
      ((analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
        (analyticAt_const.sub analyticAt_id) (one_sub_ne_zero_of_norm_lt_one w hn))
  have hd := (globalOriginalSchwarz_hasDerivAt hp).comp w (inverseCayley_hasDerivAt hn)
  have hd0 : deriv (fun v : ℂ => globalOriginalSchwarz (inverseCayley v)) w ≠ 0 := by
    change deriv (globalOriginalSchwarz ∘ inverseCayley) w ≠ 0
    rw [hd.deriv]
    exact mul_ne_zero (by
      rw [← (globalOriginalSchwarz_hasDerivAt hp).deriv]
      exact globalOriginalSchwarz_deriv_ne_zero hp) (inverseCayley_derivative_ne_zero hn)
  let hs := ha.hasStrictDerivAt.hasStrictFDerivAt_equiv hd0
  exact ⟨hs.toOpenPartialHomeomorph _, hs.mem_toOpenPartialHomeomorph_source, rfl⟩

theorem actualClosedDiskMap_localHomeomorph :
    IsLocalHomeomorphOn actualClosedDiskMap diskInterior := by
  let i : ball (0 : ℂ) 1 → ClosedDisk := Set.inclusion ball_subset_closedBall
  have hi : Topology.IsOpenEmbedding i :=
    Topology.IsOpenEmbedding.inclusion ball_subset_closedBall
      (isOpen_ball.preimage continuous_subtype_val)
  have hc : IsLocalHomeomorphOn (fun w : ball (0 : ℂ) 1 =>
      globalOriginalSchwarz (inverseCayley w)) univ :=
    cayleySchwarz_localHomeomorph.comp
      (isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn)
      (fun w _ => w.property)
  have he : (fun w : ball (0 : ℂ) 1 => globalOriginalSchwarz (inverseCayley w)) =
      actualClosedDiskMap ∘ i := by
    funext w
    change globalOriginalSchwarz (inverseCayley w) = actualClosedDiskValue (i w)
    exact (actualClosedDiskValue_interior (w := i w)
      (mem_ball_zero_iff.mp w.property)).symm
  rw [he] at hc
  have hr := hc.of_comp_right hi.isLocalHomeomorph.isLocalHomeomorphOn
  have hset : i '' univ = diskInterior := by
    ext w
    constructor
    · rintro ⟨v, _, rfl⟩
      exact show ‖(v : ℂ)‖ < 1 from mem_ball_zero_iff.mp v.property
    · intro hw
      refine ⟨⟨w.val, mem_ball_zero_iff.mpr hw⟩, mem_univ _, ?_⟩
      rfl
  rwa [hset] at hr

theorem actualDiskHomeomorph_exists :
    ∃ e : ball (0 : ℂ) 1 ≃ₜ boundedJordanDomain originalSchwarzCurve,
      ∀ w, (e w : ℂ) = globalOriginalSchwarz (inverseCayley w) := by
  obtain ⟨e, he⟩ := exists_complex_interior_homeomorph actualClosedDiskMap
    actualClosedDiskMap_localHomeomorph actualDiskBoundary actualClosedDiskMap_boundary
  refine ⟨e, fun w => ?_⟩
  rw [he]
  apply actualClosedDiskValue_interior
  change ‖(w : ℂ)‖ < 1
  exact mem_ball_zero_iff.mp w.property

/-- The domain is the actual open upper half plane with its induced topology. -/
def actualParameterHalfPlaneHomeomorph : upperParameterDomain ≃ₜ ℍ where
  toFun s := ⟨s, s.property⟩
  invFun s := ⟨s, s.im_pos⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr continuous_subtype_val
  continuous_invFun := UpperHalfPlane.continuous_coe.subtype_mk _

def actualGlobalSchwarzHomeomorph :
    upperParameterDomain ≃ₜ boundedJordanDomain originalSchwarzCurve :=
  (actualParameterHalfPlaneHomeomorph.trans cayleyHomeomorph).trans
    actualDiskHomeomorph_exists.choose

theorem actualGlobalSchwarzHomeomorph_val (s : upperParameterDomain) :
    (actualGlobalSchwarzHomeomorph s : ℂ) = globalOriginalSchwarz s := by
  change (actualDiskHomeomorph_exists.choose
    (cayleyHomeomorph (actualParameterHalfPlaneHomeomorph s)) : ℂ) = _
  rw [actualDiskHomeomorph_exists.choose_spec]
  exact congrArg globalOriginalSchwarz
    (congrArg (fun z : ℍ => (z : ℂ))
      (cayleyHomeomorph.symm_apply_apply (actualParameterHalfPlaneHomeomorph s)))

theorem globalOriginalSchwarz_injOn : Set.InjOn globalOriginalSchwarz upperParameterDomain := by
  intro s hs t ht h
  have hh : actualGlobalSchwarzHomeomorph ⟨s, hs⟩ = actualGlobalSchwarzHomeomorph ⟨t, ht⟩ := by
    apply Subtype.ext
    simpa only [actualGlobalSchwarzHomeomorph_val] using h
  exact congrArg Subtype.val (actualGlobalSchwarzHomeomorph.injective hh)

theorem globalOriginalSchwarz_image :
    globalOriginalSchwarz '' upperParameterDomain = boundedJordanDomain originalSchwarzCurve := by
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (actualGlobalSchwarzHomeomorph_val ⟨s, hs⟩) ▸
      (actualGlobalSchwarzHomeomorph ⟨s, hs⟩).property
  · intro hz
    obtain ⟨s, hs⟩ := actualGlobalSchwarzHomeomorph.surjective ⟨z, hz⟩
    exact ⟨s, s.property, (actualGlobalSchwarzHomeomorph_val s).symm.trans
      (congrArg Subtype.val hs)⟩

theorem originalSchwarzMap_injOn_Omega : Set.InjOn originalSchwarzMap note9FullDomain := by
  intro s hs t ht h
  apply globalOriginalSchwarz_injOn hs.1 ht.1
  rwa [globalOriginalSchwarz_eq_local hs, globalOriginalSchwarz_eq_local ht]

theorem actualGlobalSchwarzHomeomorph_Omega {s : ℂ} (hs : s ∈ note9FullDomain) :
    (actualGlobalSchwarzHomeomorph ⟨s, hs.1⟩ : ℂ) = originalSchwarzMap s :=
  (actualGlobalSchwarzHomeomorph_val _).trans (globalOriginalSchwarz_eq_local hs)

end WP.Analysis.PainleveGlobalUnivalence
