import Papers.WP.Proof.Local.CutTree.WallDeckAction
import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.NativeCover
import Papers.WP.Proof.Geometry.CyclicCoordinateArea

/-! A physical halfplane has infinite image area when the actual deck
maps that identify points in it preserve its whole boundary line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.CutNielsen

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.CutTree
open WP.V5.Local.ConformalWitness.CompactTopology
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicBoundary
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

private theorem offDiagonal_zero_action_eq (M : SL(2,ℝ)) (hb : M 0 1 = 0) (hc : M 1 0 = 0)
    (z : ℍ) : M • z = diagonal (Real.log (M 0 0 ^ 2)) • z := by
  have hdet : M 0 0 * M 1 1 = 1 := by
    simpa only [Matrix.det_fin_two,hb,hc,zero_mul,sub_zero] using M.property
  have ha : M 0 0 ≠ 0 := by intro he; rw [he,zero_mul] at hdet; norm_num at hdet
  have hd : M 1 1 ≠ 0 := by intro he; rw [he,mul_zero] at hdet; norm_num at hdet
  have hCoef : (M 0 0 : ℂ) = (M 0 0 : ℂ)^2 * (M 1 1 : ℂ) := by
    exact_mod_cast (show M 0 0 = M 0 0^2 * M 1 1 by
      rw [sq,mul_assoc,hdet,mul_one])
  apply UpperHalfPlane.ext
  rw [diagonal_smul, UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply,hb,hc,Complex.ofReal_zero,zero_mul,add_zero,zero_add,
    Real.exp_log (sq_pos_of_ne_zero ha),Complex.real_smul,Complex.ofReal_pow]
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr hd)).mpr
  linear_combination (z : ℂ) * hCoef

/-- Identification of points of a genuine halfplane by the ambient deck
group forces the projected halfplane to have infinite original area,
when each identifying deck map preserves the physical boundary line. -/
theorem halfplane_projected_area_eq_top (Gamma : SurfaceGroup)
    (Q : QuotientGeometrySpecification Gamma) (P : SL(2,ℝ))
    (sign : ℝ) (hSign : sign ≠ 0) :
    let D := {z : ℍ | 0 < sign * (P⁻¹ • z).re}
    (∀ (g : Deck Gamma) (z : ℍ), z ∈ D → (g : PSL2) • z ∈ D →
      ∀ t : ℝ, (g : PSL2) • conjugateAxis P t ∈ range (conjugateAxis P)) →
    area Gamma (projection Gamma '' D) = ⊤ := by
  dsimp only
  intro hLine
  let f := fun z : ℍ => P • z
  let D := {z : ℍ | 0 < sign * (P⁻¹ • z).re}
  let o := conjugateAxis P 0
  let := WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree
    Gamma.val.group Gamma.property.2
  obtain ⟨U,hU,ho,hInj⟩ :=
    (projection_isLocalHomeomorph Gamma).isLocallyInjective o
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hU o ho
  let A := {u : ℝ | 0 < sign*u}
  let B := A ×ˢ Ico 0 r
  let T := f '' (planeCoordinates.symm '' B)
  have hA : IsOpen A := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hB : MeasurableSet B := hA.measurableSet.prod measurableSet_Ico
  have hT : MeasurableSet T := (Homeomorph.smul P).measurableEmbedding.measurableSet_image.mpr
    (planeCoordinates.symm.measurableEmbedding.measurableSet_image.mpr hB)
  have hD : T ⊆ D := by
    rintro z ⟨_,⟨p,hp,rfl⟩,rfl⟩
    change 0 < sign * (P⁻¹ • (P • planeCoordinates.symm p)).re
    rw [inv_smul_smul]
    change 0 < sign * (p.1 * Real.exp p.2)
    rw [←mul_assoc]
    exact mul_pos hp.1 (Real.exp_pos _)
  have hVolume : volume T = ⊤ := by
    have hm : MeasurePreserving f volume volume :=
      measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P) volume
    have h := hm.setLIntegral_comp_emb (Homeomorph.smul P).measurableEmbedding
        (fun _ => (1 : ℝ≥0∞)) (planeCoordinates.symm '' B)
    have he : volume T = volume (planeCoordinates.symm '' B) := by
      simpa only [lintegral_one,Measure.restrict_apply_univ] using h.symm
    rw [he,volume_image_planeCoordinates_symm hB]
    have hAVol : volume A = ⊤ := by
      rcases lt_or_gt_of_ne hSign with hn | hp
      · have heA : A = Iio 0 := by
          ext x
          change 0 < sign * x ↔ x < 0
          exact ⟨fun h => ((mul_pos_iff.mp h).resolve_left (fun k => hn.not_gt k.1)).2,
            mul_pos_of_neg_of_neg hn⟩
        rw [heA,Real.volume_Iio]
      · have heA : A = Ioi 0 := by
          ext x
          exact mul_pos_iff_of_pos_left hp
        rw [heA,Real.volume_Ioi]
    change (volume.prod volume) (A ×ˢ Ico 0 r) = _
    rw [Measure.prod_prod,hAVol,Real.volume_Ico,sub_zero,
      ENNReal.top_mul (ENNReal.ofReal_ne_zero_iff.mpr hr)]
  have hProjInj : InjOn (projection Gamma) T := by
    rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩ _ ⟨_,⟨p,hp,rfl⟩,rfl⟩ hEq
    obtain ⟨g,hg⟩ := (projection_eq_iff Gamma _ _).mp hEq
    have hqD : f (planeCoordinates.symm q) ∈ D := hD ⟨_,⟨q,hq,rfl⟩,rfl⟩
    have hpD : (g : PSL2) • f (planeCoordinates.symm q) ∈ D :=
      hg.symm ▸ hD ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨M,hb,hc,hM⟩ := deck_preserving_line_frame Gamma P g
      (hLine g (f (planeCoordinates.symm q)) hqD hpD)
    let L := Real.log (M 0 0 ^ 2)
    have hShift (z : ℍ) : (g : PSL2) • f z = f (diagonal L • z) := by
      rw [hM]
      dsimp only [f]
      rw [inv_smul_smul,offDiagonal_zero_action_eq M hb hc]
    have hPoint : diagonal L • planeCoordinates.symm q = planeCoordinates.symm p :=
      (isometry_smul ℍ P).injective ((hShift _).symm.trans hg)
    have heq := congrArg (fun z => (planeCoordinates z).2) hPoint
    rw [planeCoordinates_diagonal,planeCoordinates.apply_symm_apply,planeCoordinates.apply_symm_apply] at heq
    change q.2+L=p.2 at heq
    have hSmall : |L| < r := by
      have hq' : q.2 ∈ Ico 0 r := hq.2
      have hp' : p.2 ∈ Ico 0 r := hp.2
      exact abs_lt.mpr ⟨by linarith only [hq'.2,hp'.1,heq],by linarith only [hq'.1,hp'.2,heq]⟩
    have hMove : (g : PSL2) • o = conjugateAxis P L := by
      change (g : PSL2) • f (axis 0) = f (axis L)
      rw [hShift,diagonal_axis,zero_add]
    have hDist : dist ((g : PSL2) • o) o = |L| := by
      rw [hMove]
      change dist (conjugateAxis P L) (conjugateAxis P 0) = _
      rw [(isometry_conjugateAxis P).dist_eq,Real.dist_eq,sub_zero]
    have hAt : (g : PSL2) • o = o := hInj (hBall (by simpa only [mem_ball,hDist] using hSmall))
      ho ((projection_eq_iff Gamma _ _).mpr ⟨g⁻¹,inv_smul_smul (g : PSL2) o⟩)
    have hOne : g = 1 := IsCancelSMul.eq_one_of_smul hAt
    simpa only [hOne,Subgroup.coe_one,one_smul] using hg
  have hMass : area Gamma (projection Gamma '' T) = ⊤ :=
    (Q.2.2.2.2.2.2.2 T hT hProjInj).trans hVolume
  exact top_le_iff.mp (hMass ▸ measure_mono (image_mono hD))

end WP.V5.Local.CutNielsen
