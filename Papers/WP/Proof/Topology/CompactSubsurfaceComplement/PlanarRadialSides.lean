import Papers.WP.Proof.Topology.Annulus.LoopCircleEmbedding
import Mathlib.Topology.Connected.LocallyPathConnected

/-! Unit-circle points have arbitrarily small planar neighborhoods with
connected pieces on both physical sides. Use one polar product chart on
the punctured complex plane, including radii below and above one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry

private abbrev UnitSphere := sphere (0 : ℂ) 1
private abbrev PositiveRadius := Ioi (0 : ℝ)
private abbrev PuncturedPlane := {z : ℂ // z ≠ 0}

private def puncturedPlaneRadial : (UnitSphere × PositiveRadius) ≃ₜ PuncturedPlane where
  toFun p := ⟨p.2.val • p.1.val, smul_ne_zero p.2.property.ne'
    (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp p.1.property]; norm_num))⟩
  invFun z := (⟨‖z.val‖⁻¹ • z.val, by
      have hn := norm_pos_iff.mpr z.property
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_cancel₀ hn.ne']⟩, ⟨‖z.val‖,norm_pos_iff.mpr z.property⟩)
  left_inv p := by
    rcases p with ⟨⟨z,hz⟩,⟨r,hr⟩⟩
    have hNorm := mem_sphere_zero_iff_norm.mp hz
    have hr0 : 0 < r := hr
    apply Prod.ext <;> apply Subtype.ext
    · simp only [norm_smul,Real.norm_of_nonneg hr0.le,hNorm,mul_one,smul_smul,
        inv_mul_cancel₀ hr0.ne',one_smul]
    · simp only [norm_smul,Real.norm_of_nonneg hr0.le,hNorm,mul_one]
  right_inv z := by
    apply Subtype.ext
    simp only [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr z.property),one_smul]
  continuous_toFun := ((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact ((continuous_norm.comp continuous_subtype_val).inv₀
        (fun z => norm_ne_zero_iff.mpr z.property)).smul continuous_subtype_val
    · exact (continuous_norm.comp continuous_subtype_val).subtype_mk _

private theorem isPreconnected_radial_cut (ε : ℝ) (S : Set ℝ) (hS : Convex ℝ S) :
    IsPreconnected (ball (⟨1,by norm_num⟩ : PositiveRadius) ε ∩ Subtype.val ⁻¹' S) := by
  apply IsEmbedding.subtypeVal.isInducing.isPreconnected_image.mp
  have he : (Subtype.val : PositiveRadius → ℝ) ''
      (ball (⟨1,by norm_num⟩ : PositiveRadius) ε ∩ Subtype.val ⁻¹' S) =
      (Ioi 0 ∩ ball (1 : ℝ) ε) ∩ S := by
    ext r
    constructor
    · rintro ⟨z,⟨hz,hS⟩,rfl⟩
      exact ⟨⟨z.property,hz⟩,hS⟩
    · rintro ⟨⟨hr,hε⟩,hS⟩
      exact ⟨⟨r,hr⟩,⟨hε,hS⟩,rfl⟩
  rw [he]
  exact (((convex_Ioi (0 : ℝ)).inter (convex_ball _ _)).inter hS).isPreconnected

/-- In every original planar neighborhood of a unit-circle point, a smaller
open one has connected intersections with the true disk interior and
exterior. -/
theorem exists_open_connected_radial_sides (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1)
    (U : Set ℂ) (hU : IsOpen U) (hzU : z ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      IsPreconnected (V ∩ ball (0 : ℂ) 1) ∧
      IsPreconnected (V ∩ (closedBall (0 : ℂ) 1)ᶜ) := by
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace LoopCircle :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot loopCircleEndpoint))
  let : LocallyPathConnectedSpace UnitSphere := WP.Topology.SimpleLoopPrimitive.circleDomain.locallyPathConnectedSpace
  let P : (UnitSphere × PositiveRadius) → ℂ := fun q => (puncturedPlaneRadial q).val
  have hP : Continuous P := continuous_subtype_val.comp puncturedPlaneRadial.continuous
  have hPopen : IsOpenMap P :=
    (isClosed_singleton.isOpen_compl : IsOpen ({0} : Set ℂ)ᶜ).isOpenMap_subtype_val.comp
      puncturedPlaneRadial.isOpenMap
  have hNorm (q : UnitSphere × PositiveRadius) : ‖P q‖ = q.2.val := by
    change ‖q.2.val • q.1.val‖ = q.2.val
    rw [norm_smul,Real.norm_of_nonneg q.2.property.le,mem_sphere_zero_iff_norm.mp q.1.property,
      mul_one]
  let u : UnitSphere := ⟨z,hz⟩
  let r₀ : PositiveRadius := ⟨1,by norm_num⟩
  have hCenter : P (u,r₀) = z := one_smul ℝ z
  have hU' : IsOpen (P ⁻¹' U) := hU.preimage hP
  have hu₀ : (u,r₀) ∈ P ⁻¹' U := by change P (u,r₀) ∈ U; rw [hCenter]; exact hzU
  obtain ⟨S,T,hS,hT,hu,hr,hST⟩ := isOpen_prod_iff.mp hU' u r₀ hu₀
  obtain ⟨J,hJS,hJ,huJ,hJConn⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    (inferInstance : LocallyConnectedSpace UnitSphere) u S (hS.mem_nhds hu)
  obtain ⟨ε,hε,hεT⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds hr)
  let R := ball r₀ ε
  let V := P '' (J ×ˢ R)
  have hPU : J ×ˢ R ⊆ P ⁻¹' U := (prod_mono hJS hεT).trans hST
  refine ⟨V,hPopen _ (hJ.prod isOpen_ball),⟨(u,r₀),⟨huJ,mem_ball_self hε⟩,hCenter⟩,
    image_subset_iff.mpr hPU,?_,?_⟩
  · have he : V ∩ ball (0 : ℂ) 1 = P '' (J ×ˢ (R ∩ Subtype.val ⁻¹' Iio 1)) := by
      ext x
      constructor
      · rintro ⟨⟨q,hq,rfl⟩,hx⟩
        have hq₀ : q.2.val < 1 := (hNorm q) ▸ (mem_ball_zero_iff.mp hx)
        exact ⟨q,⟨hq.1,hq.2,hq₀⟩,rfl⟩
      · rintro ⟨q,⟨hq,hrq,hlt⟩,rfl⟩
        exact ⟨⟨q,⟨hq,hrq⟩,rfl⟩,mem_ball_zero_iff.mpr ((hNorm q).symm ▸ hlt)⟩
    rw [he]
    exact (hJConn.isPreconnected.prod (isPreconnected_radial_cut ε (Iio 1)
      (convex_Iio _))).image P hP.continuousOn
  · have he : V ∩ (closedBall (0 : ℂ) 1)ᶜ = P '' (J ×ˢ (R ∩ Subtype.val ⁻¹' Ioi 1)) := by
      ext x
      constructor
      · rintro ⟨⟨q,hq,rfl⟩,hx⟩
        have hx' : 1 < ‖P q‖ := lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)
        rw [hNorm] at hx'
        exact ⟨q,⟨hq.1,hq.2,hx'⟩,rfl⟩
      · rintro ⟨q,⟨hq,hrq,hlt⟩,rfl⟩
        refine ⟨⟨q,⟨hq,hrq⟩,rfl⟩,fun hx => ?_⟩
        have hx' := mem_closedBall_zero_iff.mp hx
        rw [hNorm] at hx'
        exact (not_le_of_gt hlt) hx'
    rw [he]
    exact (hJConn.isPreconnected.prod (isPreconnected_radial_cut ε (Ioi 1)
      (convex_Ioi _))).image P hP.continuousOn

end WP.V5.Stage1.SupportRelativeCandidate
