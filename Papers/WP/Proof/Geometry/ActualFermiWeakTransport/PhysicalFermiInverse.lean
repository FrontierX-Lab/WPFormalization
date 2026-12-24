import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.OriginalH1Gluing
import Papers.WP.Proof.Geometry.ActualFermiCollarPullback.FermiAreaChange

/-! The actual smooth inverse Fermi coordinates and the exact open strip
image. These are owned constructions, with no Sobolev transportation assumed. -/

noncomputable section

open Set
open scoped UpperHalfPlane

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

def physicalFermiInverse (ell : ℝ) (p : Plane) : Plane :=
  (Real.arsinh (p.1 / p.2),
    (Real.log p.2 + Real.log (Real.cosh (Real.arsinh (p.1 / p.2)))) / ell)

theorem physicalFermiInverse_fermiPlane (ell : ℝ) (hell : ell ≠ 0) (p : Plane) :
    physicalFermiInverse ell (fermiPlane ell p) = p :=
  (physicalFermiHomeomorph ell hell).symm_apply_apply p

theorem fermiPlane_physicalFermiInverse (ell : ℝ) (hell : ell ≠ 0)
    (p : Plane) (hp : p ∈ upperPlane) :
    fermiPlane ell (physicalFermiInverse ell p) = p := by
  let z : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
  have h := (physicalFermiHomeomorph ell hell).apply_symm_apply z
  exact congrArg (fun z : ℍ => (z.re, z.im)) h

theorem contDiffOn_physicalFermiInverse (ell : ℝ) :
    ContDiffOn ℝ 1 (physicalFermiInverse ell) upperPlane := by
  have hr : ContDiffOn ℝ 1 (fun p : Plane => Real.arsinh (p.1 / p.2)) upperPlane :=
    Real.contDiff_arsinh.comp_contDiffOn
      (contDiff_fst.contDiffOn.div contDiff_snd.contDiffOn (fun _ hp => ne_of_gt hp))
  have hs : ContDiffOn ℝ 1
      (fun p : Plane => (Real.log p.2 + Real.log (Real.cosh (Real.arsinh (p.1 / p.2)))) / ell)
      upperPlane :=
    ((contDiff_snd.contDiffOn.log (fun _ hp => ne_of_gt hp)).add
      ((Real.contDiff_cosh.comp_contDiffOn hr).log
        (fun p _ => ne_of_gt (Real.cosh_pos _)))).div_const ell
  exact hr.prodMk hs

def physicalFermiStrip (ell lo hi : ℝ) : Set Plane :=
  upperPlane ∩ physicalFermiInverse ell ⁻¹' openCylinder lo hi

theorem isOpen_physicalFermiStrip (ell lo hi : ℝ) : IsOpen (physicalFermiStrip ell lo hi) :=
  (contDiffOn_physicalFermiInverse ell).continuousOn.isOpen_inter_preimage
    (isOpen_lt continuous_const continuous_snd)
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const))

theorem fermiPlane_maps_strip (ell lo hi : ℝ) (hell : ell ≠ 0) :
    MapsTo (fermiPlane ell) (openCylinder lo hi) (physicalFermiStrip ell lo hi) := by
  intro p hp
  refine ⟨(fermiPoint p.1 (ell * p.2)).im_pos, ?_⟩
  change physicalFermiInverse ell (fermiPlane ell p) ∈ openCylinder lo hi
  rw [physicalFermiInverse_fermiPlane ell hell]
  exact hp

theorem physicalFermiInverse_maps_strip (ell lo hi : ℝ) :
    MapsTo (physicalFermiInverse ell) (physicalFermiStrip ell lo hi) (openCylinder lo hi) :=
  fun _ hp => hp.2

theorem physicalFermiStrip_eq_image (ell lo hi : ℝ) (hell : ell ≠ 0) :
    physicalFermiStrip ell lo hi = fermiPlane ell '' openCylinder lo hi := by
  apply Subset.antisymm
  · intro p hp
    exact ⟨physicalFermiInverse ell p, hp.2, fermiPlane_physicalFermiInverse ell hell p hp.1⟩
  · exact image_subset_iff.mpr (fermiPlane_maps_strip ell lo hi hell)

end WP.V5.Stage1.FermiCollar
