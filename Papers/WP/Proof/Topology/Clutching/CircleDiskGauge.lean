import Papers.WP.Proof.Topology.Clutching.ComplexPhase

noncomputable section
namespace WP.CircleLift
open Set Topology
open scoped unitInterval

abbrev ClosedDisk := {z : ℂ // ‖z‖ ≤ 1}

def boundaryPoint (z : Circle) : ClosedDisk := ⟨z,by simp⟩

lemma boundaryPoint_continuous : Continuous boundaryPoint := continuous_subtype_val.subtype_mk _

def radialPoint (s : I) (z : Circle) : ClosedDisk :=
  ⟨(1-(s:ℝ)) • (z:ℂ), by
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr s.2.2)]
    exact sub_le_self _ s.2.1⟩

lemma radialPoint_continuous : Continuous (fun p : I × Circle => radialPoint p.1 p.2) := by
  apply Continuous.subtype_mk
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)

lemma radialPoint_zero (z : Circle) : radialPoint 0 z = boundaryPoint z := by
  apply Subtype.ext
  simp [radialPoint,boundaryPoint]

lemma radialPoint_one (z : Circle) : radialPoint 1 z = (⟨0,by simp⟩ : ClosedDisk) := by
  apply Subtype.ext
  simp [radialPoint]

def boundaryMap (f : C(ClosedDisk,Circle)) : C(Circle,Circle) :=
  f.comp ⟨boundaryPoint,boundaryPoint_continuous⟩

/-- An explicit radial contraction of the actual normalized boundary loop. -/
def boundaryNullHomotopy (f : C(ClosedDisk,Circle)) :
    (normalizedLoop (boundaryMap f)).Homotopy (Path.refl 1) where
  toFun p := f (radialPoint p.1 (turnLoop 1 p.2)) / f (radialPoint p.1 1)
  continuous_toFun := by
    exact (f.continuous.comp (radialPoint_continuous.comp
      (continuous_fst.prodMk ((turnLoop 1).continuous.comp continuous_snd)))).div'
      (f.continuous.comp (radialPoint_continuous.comp (continuous_fst.prodMk continuous_const)))
  map_zero_left t := by
    simp only [radialPoint_zero]
    rfl
  map_one_left t := by
    change f (radialPoint 1 (turnLoop 1 t)) / f (radialPoint 1 1) = 1
    simp only [radialPoint_one, div_self']
  prop' s t ht := by
    rcases ht with ht | ht
    · subst t
      change f (radialPoint s (turnLoop 1 0)) / f (radialPoint s 1) =
        (normalizedLoop (boundaryMap f)) 0
      simp only [Path.source, div_self']
    · have ht' : t = 1 := ht
      subst t
      change f (radialPoint s (turnLoop 1 1)) / f (radialPoint s 1) =
        (normalizedLoop (boundaryMap f)) 1
      simp only [Path.target, div_self']

lemma boundary_winding_zero (f : C(ClosedDisk,Circle)) :
    winding (normalizedLoop (boundaryMap f)) = 0 :=
  (winding_homotopic ⟨boundaryNullHomotopy f⟩).trans winding_refl

/-- Every actual continuous nowhere-zero complex gauge on the closed disk has zero winding
on its boundary after radial normalization. -/
lemma nonzero_disk_gauge_winding_zero (f : C(ClosedDisk,ℂ)) (hf : ∀ z, f z ≠ 0) :
    winding (normalizedLoop (boundaryMap (phaseMap f hf))) = 0 :=
  boundary_winding_zero _

/-- Actual complex conjugation on the closed coordinate disk. On its boundary this is inversion. -/
def diskConj : C(ClosedDisk, ClosedDisk) where
  toFun z := ⟨star (z : ℂ), by simpa only [norm_star] using z.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.star

lemma diskConj_boundary (z : Circle) :
    diskConj (boundaryPoint z) = boundaryPoint z⁻¹ := by
  apply Subtype.ext
  change star (z : ℂ) = (z⁻¹ : Circle)
  exact (Circle.coe_inv_eq_conj z).symm

lemma diskConj_involutive (z : ClosedDisk) : diskConj (diskConj z) = z := by
  apply Subtype.ext
  exact star_star (z : ℂ)

lemma conjugate_boundary_winding_zero (f : C(ClosedDisk, Circle)) :
    winding (normalizedLoop (boundaryMap (f.comp diskConj))) = 0 :=
  boundary_winding_zero _

lemma conjugate_boundaryMap_apply (f : C(ClosedDisk, Circle)) (z : Circle) :
    boundaryMap (f.comp diskConj) z = boundaryMap f z⁻¹ := by
  change f (diskConj (boundaryPoint z)) = f (boundaryPoint z⁻¹)
  rw [diskConj_boundary]

lemma nonzero_conjugate_disk_gauge_winding_zero
    (f : C(ClosedDisk, ℂ)) (hf : ∀ z, f z ≠ 0) :
    winding (normalizedLoop (boundaryMap ((phaseMap f hf).comp diskConj))) = 0 :=
  conjugate_boundary_winding_zero _

end WP.CircleLift
