import Papers.WP.Proof.Topology.Clutching.FreePuncturedWinding
import Papers.WP.Proof.Topology.Clutching.ComplexDiskClamp

/-! Shrinking the support of a plane homeomorphism fixes one chosen
puncture throughout. The support estimate gives joint continuity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped unitInterval

namespace WP.Topology.PunctureAlexander

open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive (mapLoop mapLoop_eq_of_pointwise)
open WP.Topology.FreePuncturedWinding (mapLoop_freelyHomotopic)
open WP.ComplexPhaseHomotopy (PuncturedComplex)
open WP.CircleLift (diskClamp diskClamp_fixed clampScale_pos)

private def squeezeSupport (h : ℂ ≃ₜ ℂ) (t : I) (z : ℂ) : ℂ :=
  if t.val = 0 then z else t.val • h (t.val⁻¹ • z)

private theorem squeezeSupport_dist (h : ℂ ≃ₜ ℂ) (B : ℝ) (hB : ∀ z, ‖h z-z‖ ≤ B)
    (t : I) (z : ℂ) : dist (squeezeSupport h t z) z ≤ t.val*B := by
  by_cases ht : t.val = 0
  · simp [squeezeSupport,ht]
  · rw [squeezeSupport,ite_eq_right ht,dist_eq_norm]
    have he : t.val • h (t.val⁻¹ • z)-z = t.val • (h (t.val⁻¹ • z)-(t.val⁻¹ • z)) := by
      rw [smul_sub,smul_inv_smul₀ ht]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact mul_le_mul_of_nonneg_left (hB _) t.property.1

private theorem squeezeSupport_continuous (h : ℂ ≃ₜ ℂ) (B : ℝ) (hB : ∀ z, ‖h z-z‖ ≤ B) :
    Continuous (fun p : I × ℂ => squeezeSupport h p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let s (q : I × ℂ) := q.1.val
  have hs : Continuous s := continuous_subtype_val.comp continuous_fst
  by_cases h0 : p.1.val = 0
  · change Tendsto _ (𝓝 p) (𝓝 (squeezeSupport h p.1 p.2))
    rw [show squeezeSupport h p.1 p.2 = p.2 by simp [squeezeSupport,h0]]
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hCont : Continuous (fun q : I × ℂ => s q * B + dist q.2 p.2) :=
      (hs.mul continuous_const).add (continuous_snd.dist continuous_const)
    have hT : Tendsto (fun q : I × ℂ => s q * B + dist q.2 p.2) (𝓝 p) (𝓝 0) := by
      have hh := hCont.continuousAt (x := p)
      change Tendsto _ (𝓝 p) (𝓝 (s p * B + dist p.2 p.2)) at hh
      simpa only [s,h0,zero_mul,dist_self,add_zero] using hh
    exact squeeze_zero (fun _ => dist_nonneg) (fun q =>
      (dist_triangle _ q.2 _).trans (add_le_add (squeezeSupport_dist h B hB q.1 q.2) le_rfl)) hT
  · have hNear : ∀ᶠ q : I × ℂ in 𝓝 p, s q ≠ 0 := (isOpen_ne.preimage hs).mem_nhds h0
    have hEq : (fun q : I × ℂ => squeezeSupport h q.1 q.2) =ᶠ[𝓝 p]
        (fun q => s q • h ((s q)⁻¹ • q.2)) := by
      filter_upwards [hNear] with q hq
      simp only [squeezeSupport,ite_eq_right (show q.1.val ≠ 0 from hq),s]
    apply (continuousAt_congr hEq).mpr
    exact hs.continuousAt.smul (h.continuous.continuousAt.comp
      ((hs.continuousAt.inv₀ h0).smul continuous_snd.continuousAt))

private def punctureDiskDilation (s : ℝ) (hs : s ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := s • z
  invFun z := s⁻¹ • z
  left_inv := inv_smul_smul₀ hs
  right_inv := smul_inv_smul₀ hs
  continuous_toFun := continuous_const_smul _
  continuous_invFun := continuous_const_smul _

/-- A local correction supported in a puncture disk has an actual isotopy
from the identity that fixes its center and everything outside the same disk. -/
theorem exists_puncture_disk_supported_isotopy
    (h : ℂ ≃ₜ ℂ) (h0 : h 0 = 0) (R : ℝ) (hR : 0 < R)
    (hId : EqOn h id (Metric.closedBall (0 : ℂ) R)ᶜ) :
    ∃ F : I → ℂ ≃ₜ ℂ, F 0 = Homeomorph.refl ℂ ∧ F 1 = h ∧
      Continuous (fun p : I × ℂ => F p.1 p.2) ∧
      Continuous (fun p : I × ℂ => (F p.1).symm p.2) ∧
      (∀ t, F t 0 = 0) ∧
      ∀ t, EqOn (F t) id (Metric.closedBall (0 : ℂ) R)ᶜ := by
  let F (t : I) : ℂ ≃ₜ ℂ :=
    if ht : t.val = 0 then Homeomorph.refl ℂ else
      let L := punctureDiskDilation t.val ht
      L.symm.trans (h.trans L)
  have hEval (t : I) (z : ℂ) : F t z = squeezeSupport h t z := by
    by_cases ht : t.val = 0
    · simp only [F,squeezeSupport,dite_eq_left ht,ite_eq_left ht,Homeomorph.refl_apply,id_eq]
    · simp only [F,squeezeSupport,dite_eq_right ht,ite_eq_right ht]
      rfl
  have hIEval (t : I) (z : ℂ) : (F t).symm z = squeezeSupport h.symm t z := by
    by_cases ht : t.val = 0
    · simp only [F,squeezeSupport,dite_eq_left ht,ite_eq_left ht,Homeomorph.refl_symm,Homeomorph.refl_apply,id_eq]
    · simp only [F,squeezeSupport,dite_eq_right ht,ite_eq_right ht]
      rfl
  have hCont (g : ℂ ≃ₜ ℂ) (hg : EqOn g id (Metric.closedBall (0 : ℂ) R)ᶜ) :
      Continuous (fun p : I × ℂ => squeezeSupport g p.1 p.2) := by
    have hC : Continuous (fun z : ℂ => ‖g z-z‖) := (g.continuous.sub continuous_id).norm
    obtain ⟨B,hB⟩ := ((isCompact_closedBall (0 : ℂ) R).image hC).bddAbove
    have hBound (z : ℂ) : ‖g z-z‖ ≤ max B 0 := by
      by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
      · exact (hB (mem_image_of_mem _ hz)).trans (le_max_left _ _)
      · rw [hg hz,id_eq,sub_self,norm_zero]
        exact le_max_right _ _
    exact squeezeSupport_continuous g _ hBound
  have hInv : EqOn h.symm id (Metric.closedBall (0 : ℂ) R)ᶜ :=
    fun z hz => h.symm_apply_eq.mpr (hId hz).symm
  refine ⟨F,?_,?_,?_,?_,?_,?_⟩
  · apply Homeomorph.ext
    intro z
    rw [hEval]
    simp only [squeezeSupport,show (0 : I).val = 0 from rfl,ite_true,Homeomorph.refl_apply,id_eq]
  · apply Homeomorph.ext
    intro z
    rw [hEval]
    simp only [squeezeSupport,show (1 : I).val = 1 from rfl,one_ne_zero,ite_false,inv_one,one_smul]
  · exact (hCont h hId).congr (fun p => (hEval p.1 p.2).symm)
  · exact (hCont h.symm hInv).congr (fun p => (hIEval p.1 p.2).symm)
  · intro t
    rw [hEval]
    by_cases ht : t.val = 0
    · simp only [squeezeSupport,ht,ite_true]
    · rw [squeezeSupport,ite_eq_right ht,smul_zero,h0,smul_zero]
  · intro t z hz
    rw [hEval]
    by_cases ht : t.val = 0
    · simp only [squeezeSupport,ht,ite_true,id_eq]
    · have htp : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht)
      have hv : t.val⁻¹ • z ∉ Metric.closedBall (0 : ℂ) R := by
        change z ∉ Metric.closedBall (0 : ℂ) R at hz
        rw [Metric.mem_closedBall,dist_zero_right,not_le] at hz ⊢
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr t.property.1),← div_eq_inv_mul,
          lt_div_iff₀ htp]
        exact (mul_le_of_le_one_right hR.le t.property.2).trans_lt hz
      simp only [squeezeSupport,ite_eq_right ht,hId hv,id_eq,smul_inv_smul₀ ht]

/-- The supported plane map fixes the puncture throughout a genuine free
homotopy on the actual punctured plane. -/
theorem compact_support_puncture_free_homotopy
    (h : ℂ ≃ₜ ℂ) (h0 : h 0 = 0) (K : Set ℂ) (hK : IsCompact K)
    (hId : EqOn h id Kᶜ) (f : ClosedLoop PuncturedComplex) :
    ∃ g : ClosedLoop PuncturedComplex, (∀ t, (g.map t).val = h (f.map t).val) ∧ f.FreelyHomotopic g := by
  have hCont : Continuous (fun z : ℂ => ‖h z-z‖) := (h.continuous.sub continuous_id).norm
  obtain ⟨B,hB⟩ := (hK.image hCont).bddAbove
  have hBound (z : ℂ) : ‖h z-z‖ ≤ max B 0 := by
    by_cases hz : z ∈ K
    · exact (hB (mem_image_of_mem _ hz)).trans (le_max_left _ _)
    · rw [hId hz,id_eq,sub_self,norm_zero]
      exact le_max_right _ _
  have hAvoid (t : I) (z : PuncturedComplex) : squeezeSupport h t z.val ≠ 0 := by
    by_cases ht : t.val = 0
    · simpa only [squeezeSupport,ite_eq_left ht] using z.property
    · rw [squeezeSupport,ite_eq_right ht]
      apply smul_ne_zero ht
      intro hh
      have he := h.injective (hh.trans h0.symm)
      exact (smul_ne_zero (inv_ne_zero ht) z.property) he
  have hMap (x : PuncturedComplex) : h x.val ≠ 0 :=
    fun he => x.property (h.injective (he.trans h0.symm))
  let A : C(PuncturedComplex,PuncturedComplex) := ⟨fun x => ⟨h x.val,hMap x⟩,
    (h.continuous.comp continuous_subtype_val).subtype_mk hMap⟩
  refine ⟨mapLoop A f,fun _ => rfl,?_⟩
  refine ⟨{
    toFun := fun p => ⟨squeezeSupport h p.1 (f.map p.2).val,hAvoid p.1 (f.map p.2)⟩
    continuous_toFun := ((squeezeSupport_continuous h (max B 0) hBound).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp (f.map.continuous.comp continuous_snd)))).subtype_mk (fun p => hAvoid p.1 (f.map p.2))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    apply Subtype.ext
    change squeezeSupport h 0 (f.map t).val = (f.map t).val
    rw [squeezeSupport,ite_eq_left (show (0:I).val = 0 from rfl)]
  · intro t
    apply Subtype.ext
    change squeezeSupport h 1 (f.map t).val = h (f.map t).val
    rw [squeezeSupport,ite_eq_right (show (1:I).val ≠ 0 from one_ne_zero)]
    change (1:ℝ) • h ((1:ℝ)⁻¹ • (f.map t).val) = _
    simp only [inv_one,one_smul]
  · intro s
    apply Subtype.ext
    change squeezeSupport h s (f.map 0).val = squeezeSupport h s (f.map 1).val
    rw [f.closed]

abbrev PuncturedUnitDisk := {z : ℂ // ‖z‖ ≤ 1 ∧ z ≠ 0}

/-- Homotopies in the punctured plane can be clipped to the actual
punctured closed unit disk without moving either loop inside it. -/
theorem punctured_unit_disk_free_homotopy_of_plane
    (f g : ClosedLoop PuncturedUnitDisk)
    (h : (mapLoop (⟨fun x : PuncturedUnitDisk => (⟨x.val,x.property.2⟩ : PuncturedComplex),
      continuous_subtype_val.subtype_mk _⟩ : C(PuncturedUnitDisk,PuncturedComplex)) f).FreelyHomotopic
      (mapLoop (⟨fun x : PuncturedUnitDisk => (⟨x.val,x.property.2⟩ : PuncturedComplex),
      continuous_subtype_val.subtype_mk _⟩ : C(PuncturedUnitDisk,PuncturedComplex)) g)) :
    f.FreelyHomotopic g := by
  let E : C(PuncturedUnitDisk,PuncturedComplex) :=
    ⟨fun x => ⟨x.val,x.property.2⟩,continuous_subtype_val.subtype_mk _⟩
  let C : C(PuncturedComplex,PuncturedUnitDisk) := ⟨fun x =>
    ⟨(diskClamp x.val).val,(diskClamp x.val).property,div_ne_zero x.property
      (Complex.ofReal_ne_zero.mpr (clampScale_pos x.val).ne')⟩,
    (continuous_subtype_val.comp (diskClamp.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hFix (x : PuncturedUnitDisk) : C (E x) = x := by
    apply Subtype.ext
    change (diskClamp x.val).val = x.val
    exact congrArg (fun z : WP.CircleLift.ClosedDisk => z.val) (diskClamp_fixed ⟨x.val,x.property.1⟩)
  have hf : mapLoop C (mapLoop E f) = f := mapLoop_eq_of_pointwise _ _ _ (fun t => hFix (f.map t))
  have hg : mapLoop C (mapLoop E g) = g := mapLoop_eq_of_pointwise _ _ _ (fun t => hFix (g.map t))
  have hh := mapLoop_freelyHomotopic C h
  rwa [hf,hg] at hh

end WP.Topology.PunctureAlexander
