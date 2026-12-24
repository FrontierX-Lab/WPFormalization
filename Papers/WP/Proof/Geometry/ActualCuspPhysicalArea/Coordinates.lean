import Papers.WP.Proof.Geometry.CyclicCoordinateArea
import Papers.WP.Proof.Spectral.Cusps.CuspSplit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspPhysicalArea
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal

/-- Actual physical coordinate y=Y+u; the angular period stays ONE. -/
def planeShift (Y:ℝ) (p:ℝ×ℝ):ℝ×ℝ:=(0,Y)+p

def physicalPoint (Y:ℝ) (p:ℝ×ℝ):ℍ:=
  UpperHalfPlane.ofComplex ((p.1:ℂ)+((Y+p.2:ℝ):ℂ)*Complex.I)

lemma physicalPoint_coe (Y:ℝ) (p:ℝ×ℝ) (hp:0<Y+p.2):
    (physicalPoint Y p:ℂ)=Complex.measurableEquivRealProd.symm (planeShift Y p):=by
  unfold physicalPoint
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hp)]
  simp only [planeShift,Prod.fst_add,Prod.snd_add,zero_add,
    Complex.measurableEquivRealProd_symm_apply]
  apply Complex.ext <;> simp

lemma planeShift_hasFDerivAt (Y:ℝ) (p:ℝ×ℝ):
    HasFDerivAt (planeShift Y) (ContinuousLinearMap.id ℝ (ℝ×ℝ)) p:=by
  apply HasFDerivAt.of_isLittleOTVS
  have hz:(fun q:ℝ×ℝ=>planeShift Y q-planeShift Y p-
      (ContinuousLinearMap.id ℝ (ℝ×ℝ)) (q-p))=(fun _=>0):=by
    funext q
    simp only [planeShift,ContinuousLinearMap.id_apply]
    abel
  rw [hz]
  exact Asymptotics.IsLittleOTVS.zero _ _


lemma planeShift_injective (Y:ℝ):Function.Injective (planeShift Y):=by
  intro p q h
  change (0,Y)+p=(0,Y)+q at h
  exact add_left_cancel h

/-- Exact physical area of EVERY Borel cusp-coordinate piece, before any
quotient or radial/angle averaging. No integrability input is added. -/
theorem volume_image_physicalPoint (Y:ℝ) {s:Set (ℝ×ℝ)} (hs:MeasurableSet s)
    (hpos:∀p∈s,0<Y+p.2):
    volume (physicalPoint Y '' s)=∫⁻p in s,ENNReal.ofReal (1/(Y+p.2)^2):=by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have he:UpperHalfPlane.coe '' (physicalPoint Y '' s)=
      Complex.measurableEquivRealProd.symm '' (planeShift Y '' s):=by
    rw [image_image,image_image]
    apply Set.image_congr
    intro p hp
    exact physicalPoint_coe Y p (hpos p hp)
  rw [he,←Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun p _=>(planeShift_hasFDerivAt Y p).hasFDerivWithinAt) (planeShift_injective Y).injOn]
  apply setLIntegral_congr_fun hs
  intro p _hp
  dsimp only
  rw [WP.Geometry.HyperbolicArea.density_eq_ofReal]
  change ENNReal.ofReal |LinearMap.det (LinearMap.id: (ℝ×ℝ)→ₗ[ℝ](ℝ×ℝ))| *
      ENNReal.ofReal (1/(Y+p.2)^2)=_
  simp only [LinearMap.det_id,abs_one,ENNReal.ofReal_one,one_mul]


end WP.V5.Spectral.CuspPhysicalArea
