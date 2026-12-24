import Papers.WP.Proof.Geometry.ActualUnitCuspSwathTransport
import Papers.WP.Proof.Geometry.ParabolicClosedHeight

/-! The frontier of the retained core is the actual union of the
length-one horocycles, also for the infinite native surface. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicMargulis

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original open unit cusp criterion accepts all nonidentity
parabolic based loops. A proper power cannot enlarge the detected set. -/
theorem old_point_in_open_unit_cusp_iff_short_parabolic (z : ℍ) :
    (∃ c : ParabolicCuspClass Γ, OrbitSurface.projection Γ z ∈ cuspClassRegionAt Γ unitCuspCut c) ↔
      ∃ a : Γ, a ≠ 1 ∧ |Matrix.trace (a : SL(2, ℝ)).val| = 2 ∧
        dist z ((a : SL(2, ℝ)) • z) < 2 * unitCuspCut := by
  rw [old_point_in_open_cusp_iff_short_primitive Γ z unitCuspCut]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a.val,a.property.1,a.property.2.1,ha⟩
  · rintro ⟨a,hne,ht,hz⟩
    obtain ⟨b,hb,hsmall⟩ := primitive_cusp_covers_parabolic_small_mover Γ a hne ht unitCuspCut z hz
    exact ⟨⟨b,hb⟩,hsmall⟩

private theorem closure_unit_cusps :
    closure (⋃ c : ParabolicCuspClass Γ, cuspClassRegionAt Γ unitCuspCut c) =
      ⋃ c : ParabolicCuspClass Γ, closure (cuspClassRegionAt Γ unitCuspCut c) := by
  let U : Set (OrbitSurface Γ) := ⋃ c : ParabolicCuspClass Γ, cuspClassRegionAt Γ unitCuspCut c
  let D (a : primitiveParabolics Γ) := displacementRegion a.val unitCuspCut
  have hD : LocallyFinite D :=
    ((locallyFinite_deckDisplacementSublevels Γ (2 * unitCuspCut)).comp_injective
      (g := fun a : primitiveParabolics Γ => a.val) Subtype.val_injective).subset
      (fun a z h => by
        change dist z ((a.val : SL(2, ℝ)) • z) ≤ 2 * unitCuspCut
        exact (show dist z ((a.val : SL(2, ℝ)) • z) < 2 * unitCuspCut from h).le)
  have hpre : OrbitSurface.projection Γ ⁻¹' U = ⋃ a, D a := by
    ext z
    simp only [U, mem_preimage, mem_iUnion]
    change (∃ c, OrbitSurface.projection Γ z ∈ cuspClassRegionAt Γ unitCuspCut c) ↔
      ∃ a : primitiveParabolics Γ, dist z (a.val • z) < 2 * unitCuspCut
    exact old_point_in_open_cusp_iff_short_primitive Γ z unitCuspCut
  have hOpen := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  have hCont := OrbitSurface.continuous_projection Γ
  apply subset_antisymm _ (iUnion_subset fun _ => closure_mono (subset_iUnion _ _))
  intro p hp
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
  have hz : z ∈ closure (OrbitSurface.projection Γ ⁻¹' U) := by
    rw [← hOpen.preimage_closure_eq_closure_preimage hCont]
    exact hp
  rw [hpre, hD.closure_iUnion] at hz
  obtain ⟨a, ha⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨Quotient.mk (parabolicCuspSetoid Γ) a, ?_⟩
  rw [cuspClassRegionAt_mk]
  exact image_closure_subset_closure_image hCont ⟨z,ha,rfl⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem unit_displacement_eq_iff_height (a : primitiveParabolics Γ) (P : SL(2, ℝ))
    (hP : inFrame P a.val = unipotent 1 ∨ inFrame P a.val = -unipotent 1) (z : ℍ) :
    dist z ((a.val : SL(2, ℝ)) • z) = 2 * unitCuspCut ↔ (P⁻¹ • z).im = 1 := by
  rw [parabolic_equal_displacement_coordinate_height P a.val 1 hP (by norm_num)
    unitCuspCut unitCuspCut_pos]
  have hcut : cuspCutHeight 1 unitCuspCut = 0 := by
    norm_num [cuspCutHeight,unitCuspCut,Real.sinh_arsinh]
  rw [hcut]
  change Real.log (P⁻¹ • z).im = 0 ↔ _
  constructor
  · intro h
    rw [← Real.exp_log (P⁻¹ • z).im_pos, h, Real.exp_zero]
  · intro h
    rw [h, Real.log_one]

/-- The entire actual horocycle family gives the ambient frontier. The
local finiteness argument is on the upstairs deck displacements and
therefore requires no total area assumption. -/
theorem actual_unit_cusp_frontier_eq_horocycles
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ) (P : ParabolicCuspClass Γ → SL(2, ℝ))
    (hClass : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨
      inFrame (P c) (g c).val = -unipotent 1) :
    frontier {x | ∀ c : ParabolicCuspClass Γ, x ∉ cuspClassRegionAt Γ unitCuspCut c} =
      ⋃ c : ParabolicCuspClass Γ, range (physicalHorocyclePoint Γ (P c) 1 (by norm_num)) := by
  have hDistinct (c d : ParabolicCuspClass Γ) (hcd : c ≠ d) :
      ¬ ∃ b : Γ, (g d).val = b * (g c).val * b⁻¹ ∨ (g d).val = b * (g c).val⁻¹ * b⁻¹ := by
    intro he
    have h := (parabolicCuspClass_eq_iff Γ (g c) (g d)).mpr he
    rw [hClass c, hClass d] at h
    exact hcd h
  let C (c : ParabolicCuspClass Γ) := cuspClassRegionAt Γ unitCuspCut c
  have hCore : {x | ∀ c : ParabolicCuspClass Γ, x ∉ C c} = (⋃ c, C c)ᶜ := by
    ext x
    simp
  have hOpen : IsOpen (⋃ c, C c) := isOpen_iUnion (isOpen_cuspClassRegionAt Γ unitCuspCut)
  have hClose (c : ParabolicCuspClass Γ) :
      closure (C c) = closedDisplacementImage Γ (g c).val (2 * unitCuspCut) := by
    change closure (cuspClassRegionAt Γ unitCuspCut c) = _
    conv_lhs => rw [← hClass c, cuspClassRegionAt_mk]
    exact closure_cuspRegion Γ (g c).val (P c) 1 (hFrame c) (by norm_num) unitCuspCut unitCuspCut_pos
  change frontier {x | ∀ c : ParabolicCuspClass Γ, x ∉ C c} = _
  rw [hCore,frontier_compl,hOpen.frontier_eq,closure_unit_cusps Γ]
  ext p
  constructor
  · rintro ⟨hp,hnot⟩
    obtain ⟨c,hc⟩ := mem_iUnion.mp hp
    rw [hClose c] at hc
    obtain ⟨z,hz,rfl⟩ := hc
    have he : dist z (((g c).val : SL(2, ℝ)) • z) = 2 * unitCuspCut := by
      apply le_antisymm hz
      apply le_of_not_gt
      intro hlt
      exact hnot (mem_iUnion.mpr ⟨c, by
        change OrbitSurface.projection Γ z ∈ cuspClassRegionAt Γ unitCuspCut c
        rw [← hClass c, cuspClassRegionAt_mk]
        exact ⟨z,hlt,rfl⟩⟩)
    let w := (P c)⁻¹ • z
    have hw : w.im = 1 := (unit_displacement_eq_iff_height Γ (g c) (P c) (hFrame c) z).mp he
    refine mem_iUnion.mpr ⟨c,w.re,?_⟩
    change OrbitSurface.projection Γ (P c • (⟨⟨w.re,1⟩,by norm_num⟩ : ℍ)) =
      OrbitSurface.projection Γ z
    have hpoint : (⟨⟨w.re,1⟩,by norm_num⟩ : ℍ) = w :=
      UpperHalfPlane.ext_re_im rfl hw.symm
    rw [hpoint,show P c • w = z from smul_inv_smul _ _]
  · intro hp
    obtain ⟨c,x,rfl⟩ := mem_iUnion.mp hp
    let z : ℍ := ⟨⟨x,1⟩,by norm_num⟩
    refine ⟨mem_iUnion.mpr ⟨c,?_⟩,?_⟩
    · rw [hClose c]
      exact ⟨P c • z,((unit_displacement_eq_iff_height Γ (g c) (P c) (hFrame c) _).mpr
        (by rw [inv_smul_smul]; rfl)).le,rfl⟩
    · intro hMem
      obtain ⟨d,hd⟩ := mem_iUnion.mp hMem
      have hEq := actual_unit_cusp_region_eq_cut Γ (P d) (g d) (hFrame d)
      rw [hClass d] at hEq
      exact actual_unit_horocycle_outside_cusp Γ P g hFrame hDistinct c d x (hEq ▸ hd)

/-- The unit observation margin identifies the original horocycle locus,
including a tangency of two unit boundaries if it occurs. -/
theorem actual_unit_cusp_trimming_read_one_margin
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] :
    ∃ (P : ParabolicCuspClass Γ → SL(2, ℝ)) (Q : ParabolicCuspClass Δ → SL(2, ℝ)),
    ∀ {o p : ℍ} {R r : ℝ} (hr : 0 < r), R + 1 ≤ r →
      ∀ (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
          AmbientBall Δ (OrbitSurface.projection Δ p) r),
        F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
          ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le →
        ∀ (a : AmbientBall Γ (OrbitSurface.projection Γ o) r),
          dist a.val (OrbitSurface.projection Γ o) ≤ R →
          ((∀ c, a.val ∉ cuspClassRegionAt Γ unitCuspCut c) ↔
            ∀ c, (F a).val ∉ cuspClassRegionAt Δ unitCuspCut c) ∧
          ((a.val ∈ ⋃ c, range (physicalHorocyclePoint Γ (P c) 1 (by norm_num))) ↔
            (F a).val ∈ ⋃ c, range (physicalHorocyclePoint Δ (Q c) 1 (by norm_num))) := by
  classical
  choose g P hClass hFrame using exists_unit_cusp_class_frame Γ
  choose g' Q hClass' hFrame' using exists_unit_cusp_class_frame Δ
  refine ⟨P,Q,?_⟩
  intro o p R r hr hMargin F hF a ha
  have ha' : dist a.val (OrbitSurface.projection Γ o) + unitCuspCut < r := by
    linarith [unitCuspCut_lt_half]
  refine ⟨actual_unit_cusp_core_read_ambient Γ Δ hr F hF a ha',?_⟩
  rw [← actual_unit_cusp_frontier_eq_horocycles Γ g P hClass hFrame,
    ← actual_unit_cusp_frontier_eq_horocycles Δ g' Q hClass' hFrame']
  exact actual_unit_cusp_frontier_read_ambient Γ Δ hr F hF a ha'

end WP.V5.Spectral.ActualFilledNormal
