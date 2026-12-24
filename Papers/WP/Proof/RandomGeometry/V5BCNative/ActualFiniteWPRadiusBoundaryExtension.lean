import Papers.WP.Proof.Topology.ClosedDiskPrescribedBoundaryHomeomorph

/-! A radius-dependent extension of an actual sphere homeomorphism family. -/

noncomputable section

open Set Metric Filter _root_.Topology

namespace WP.V5.Brownian.BC.Geometry.ActualFiniteWPRadiusBoundaryExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "UnitSphere" => sphere (0 : E) 1

private def productFamily (H : ℝ → UnitSphere ≃ₜ UnitSphere)
    (hH : Continuous fun z : UnitSphere × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : UnitSphere × ℝ => (H z.2).symm z.1) :
    UnitSphere × Ioi (0 : ℝ) ≃ₜ UnitSphere × Ioi (0 : ℝ) where
  toFun z := (H z.2 z.1, z.2)
  invFun z := ((H z.2).symm z.1, z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun :=
    (hH.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).prodMk
      continuous_snd
  continuous_invFun :=
    (hHinv.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).prodMk
      continuous_snd

private def puncturedFamily (H : ℝ → UnitSphere ≃ₜ UnitSphere)
    (hH : Continuous fun z : UnitSphere × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : UnitSphere × ℝ => (H z.2).symm z.1) :
    ({0}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set E) :=
  (homeomorphUnitSphereProd E).trans
    ((productFamily H hH hHinv).trans (homeomorphUnitSphereProd E).symm)

open WP.Topology.PrescribedSphereExtension in
private def extendFamily (H : ℝ → UnitSphere ≃ₜ UnitSphere)
    (hH : Continuous fun z : UnitSphere × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : UnitSphere × ℝ => (H z.2).symm z.1) (x : E) : E := by
  classical
  exact if hx : x = 0 then 0 else puncturedFamily H hH hHinv (nonzeroPoint x hx)

private lemma extendFamily_zero (H : ℝ → UnitSphere ≃ₜ UnitSphere)
    (hH : Continuous fun z : UnitSphere × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : UnitSphere × ℝ => (H z.2).symm z.1) :
    extendFamily H hH hHinv 0 = 0 := by
  simp [extendFamily]

open WP.Topology.PrescribedSphereExtension in
private lemma extendFamily_of_ne_zero (H : ℝ → UnitSphere ≃ₜ UnitSphere)
    (hH : Continuous fun z : UnitSphere × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : UnitSphere × ℝ => (H z.2).symm z.1)
    {x : E} (hx : x ≠ 0) :
    extendFamily H hH hHinv x = puncturedFamily H hH hHinv (nonzeroPoint x hx) := by
  simp [extendFamily, hx]

open WP.Topology.PrescribedSphereExtension in
private lemma extendFamily_radial (H : ℝ → UnitSphere ≃ₜ UnitSphere)
    (hH : Continuous fun z : UnitSphere × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : UnitSphere × ℝ => (H z.2).symm z.1)
    {x : E} (hx : x ≠ 0) :
    extendFamily H hH hHinv x =
      ‖x‖ • (H ‖x‖ ((homeomorphUnitSphereProd E) (nonzeroPoint x hx)).1 : E) := by
  rw [extendFamily_of_ne_zero H hH hHinv hx]
  change (((homeomorphUnitSphereProd E).symm
    (H ((homeomorphUnitSphereProd E) (nonzeroPoint x hx)).2
      ((homeomorphUnitSphereProd E) (nonzeroPoint x hx)).1,
      ((homeomorphUnitSphereProd E) (nonzeroPoint x hx)).2)).val) = _
  rw [homeomorphUnitSphereProd_symm_apply_coe, homeomorphUnitSphereProd_apply_snd_coe]
  rfl

private lemma extendFamily_norm (H : ℝ → UnitSphere ≃ₜ UnitSphere)
    (hH : Continuous fun z : UnitSphere × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : UnitSphere × ℝ => (H z.2).symm z.1) (x : E) :
    ‖extendFamily H hH hHinv x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    rw [extendFamily_zero]
  · rw [extendFamily_radial H hH hHinv hx, norm_smul,
      mem_sphere_zero_iff_norm.mp (H _ _).property, Real.norm_of_nonneg (norm_nonneg x),
      mul_one]

private lemma extendFamily_continuous (H : ℝ → UnitSphere ≃ₜ UnitSphere)
    (hH : Continuous fun z : UnitSphere × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : UnitSphere × ℝ => (H z.2).symm z.1) :
    Continuous (extendFamily H hH hHinv) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt, extendFamily_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [extendFamily_norm, ContinuousAt, norm_zero] using
      (continuous_norm.continuousAt (x := (0 : E)))
  · have hc : ContinuousOn (extendFamily H hH hHinv) ({0}ᶜ : Set E) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact (continuous_subtype_val.comp (puncturedFamily H hH hHinv).continuous).congr
        (fun z => (extendFamily_of_ne_zero H hH hHinv
          (by simpa only [mem_compl_iff, mem_singleton_iff] using z.property)).symm)
    exact hc.continuousAt (isOpen_compl_singleton.mem_nhds hx)

open WP.Topology.PrescribedSphereExtension in
private lemma extendFamily_left_inv (H : ℝ → UnitSphere ≃ₜ UnitSphere)
    (hH : Continuous fun z : UnitSphere × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : UnitSphere × ℝ => (H z.2).symm z.1) (x : E) :
    extendFamily (fun r => (H r).symm) hHinv hH (extendFamily H hH hHinv x) = x := by
  by_cases hx : x = 0
  · subst x
    rw [extendFamily_zero]
    exact extendFamily_zero (fun r => (H r).symm) hHinv hH
  · have hy : extendFamily H hH hHinv x ≠ 0 := by
      intro he
      have hn := extendFamily_norm H hH hHinv x
      rw [he, norm_zero] at hn
      exact hx (norm_eq_zero.mp hn.symm)
    have hz : nonzeroPoint (extendFamily H hH hHinv x) hy =
        puncturedFamily H hH hHinv (nonzeroPoint x hx) :=
      Subtype.ext (extendFamily_of_ne_zero H hH hHinv hx)
    calc
      extendFamily (fun r => (H r).symm) hHinv hH (extendFamily H hH hHinv x) =
          puncturedFamily (fun r => (H r).symm) hHinv hH
            (nonzeroPoint (extendFamily H hH hHinv x) hy) :=
        extendFamily_of_ne_zero (fun r => (H r).symm) hHinv hH hy
      _ = x := ?_
    rw [hz]
    exact congrArg Subtype.val ((puncturedFamily H hH hHinv).symm_apply_apply (nonzeroPoint x hx))

/-- Apply the supplied sphere homeomorphism at the point's actual radius. -/
def radiusFamilyHomeomorph (H : ℝ → UnitSphere ≃ₜ UnitSphere)
    (hH : Continuous fun z : UnitSphere × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : UnitSphere × ℝ => (H z.2).symm z.1) : E ≃ₜ E where
  toFun := extendFamily H hH hHinv
  invFun := extendFamily (fun r => (H r).symm) hHinv hH
  left_inv := extendFamily_left_inv H hH hHinv
  right_inv := extendFamily_left_inv (fun r => (H r).symm) hHinv hH
  continuous_toFun := extendFamily_continuous H hH hHinv
  continuous_invFun := extendFamily_continuous (fun r => (H r).symm) hHinv hH

theorem radiusFamilyHomeomorph_norm (H : ℝ → UnitSphere ≃ₜ UnitSphere)
    (hH : Continuous fun z : UnitSphere × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : UnitSphere × ℝ => (H z.2).symm z.1) (x : E) :
    ‖radiusFamilyHomeomorph H hH hHinv x‖ = ‖x‖ :=
  extendFamily_norm H hH hHinv x

/-- Restrict the norm-preserving extension to the same closed unit ball. -/
def radiusFamilyClosedBall (H : ℝ → UnitSphere ≃ₜ UnitSphere)
    (hH : Continuous fun z : UnitSphere × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : UnitSphere × ℝ => (H z.2).symm z.1) :
    closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 :=
  (radiusFamilyHomeomorph H hH hHinv).subtype (fun x => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    change ‖x‖ ≤ 1 ↔ ‖extendFamily H hH hHinv x‖ ≤ 1
    rw [extendFamily_norm])

open WP.Topology.PrescribedSphereExtension in
theorem radiusFamilyClosedBall_sphere (H : ℝ → UnitSphere ≃ₜ UnitSphere)
    (hH : Continuous fun z : UnitSphere × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : UnitSphere × ℝ => (H z.2).symm z.1)
    (z : UnitSphere) :
    (radiusFamilyClosedBall H hH hHinv ⟨z.val, sphere_subset_closedBall z.property⟩).val =
      (H 1 z).val := by
  have hn : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have hz : z.val ≠ 0 := by
    intro he
    rw [he, norm_zero] at hn
    norm_num at hn
  change extendFamily H hH hHinv z.val = _
  rw [extendFamily_radial H hH hHinv hz]
  have hd : ((homeomorphUnitSphereProd E) (nonzeroPoint z.val hz)).1 = z := by
    apply Subtype.ext
    simp only [homeomorphUnitSphereProd_apply_fst_coe, nonzeroPoint, hn, inv_one, one_smul]
  rw [hd, hn, one_smul]

open WP.Topology.PrescribedSphereExtension in
theorem radiusFamilyHomeomorph_eq_of_eq_at_norm (H : ℝ → UnitSphere ≃ₜ UnitSphere)
    (hH : Continuous fun z : UnitSphere × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : UnitSphere × ℝ => (H z.2).symm z.1)
    {x : E} (hx : H ‖x‖ = Homeomorph.refl UnitSphere) :
    radiusFamilyHomeomorph H hH hHinv x = x := by
  change extendFamily H hH hHinv x = x
  by_cases h0 : x = 0
  · subst x
    exact extendFamily_zero H hH hHinv
  · rw [extendFamily_radial H hH hHinv h0, hx, Homeomorph.refl_apply, id_eq,
      homeomorphUnitSphereProd_apply_fst_coe, nonzeroPoint, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0),
      one_smul]

end WP.V5.Brownian.BC.Geometry.ActualFiniteWPRadiusBoundaryExtension
