import Papers.WP.Proof.Local.ConformalWitness.RibbonOrder.CalibratedOrder
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Convex.PathConnected

/-! Real radial sectors in the original complex plane, using Mathlib's true
polar homeomorphism and the SAME actual punctured-circle coordinate map. -/

noncomputable section
open Set Topology Metric

namespace WP.V5.Local.ConformalWitness.RootSectors

open WP.V5.Local.ConformalWitness.RibbonOrder

def unitDirection (z : ℂ) (hz : z ≠ 0) : Circle :=
  ((homeomorphUnitSphereProd ℂ) ⟨z, by simpa using hz⟩).1

theorem unitDirection_graph (z : ℂ) (hz : z ≠ 0) :
    ‖z‖ • (unitDirection z hz : ℂ) = z := by
  have h := congrArg Subtype.val
    ((homeomorphUnitSphereProd ℂ).symm_apply_apply ⟨z, by simpa using hz⟩)
  simpa only [homeomorphUnitSphereProd_symm_apply_coe,
    homeomorphUnitSphereProd_apply_snd_coe, unitDirection] using h

/-- These are actual positive-radius points in the original punctured plane. -/
def radialParameter (p : Circle) (q : ℝ × ℝ) : ℂ :=
  q.2 • (((poleCoordinateHomeomorph p).symm q.1).val : ℂ)

theorem continuous_radialParameter (p : Circle) : Continuous (radialParameter p) := by
  have hd : Continuous (fun q : ℝ × ℝ => ((poleCoordinateHomeomorph p).symm q.1).val) :=
    continuous_subtype_val.comp ((poleCoordinateHomeomorph p).symm.continuous.comp continuous_fst)
  have hc : Continuous (fun q : ℝ × ℝ => (((poleCoordinateHomeomorph p).symm q.1).val : ℂ)) :=
    continuous_subtype_val.comp hd
  exact continuous_snd.smul hc

theorem radialParameter_norm (p : Circle) (u h : ℝ) :
    ‖radialParameter p (u, h)‖ = |h| := by
  simp [radialParameter]

theorem radialParameter_ne_zero (p : Circle) (u h : ℝ) (hh : 0 < h) :
    radialParameter p (u, h) ≠ 0 := by
  have hn : 0 < ‖radialParameter p (u, h)‖ := by
    rw [radialParameter_norm, abs_of_pos hh]
    exact hh
  exact norm_pos_iff.mp hn

theorem radialParameter_polar (p : Circle) (u h : ℝ) (hh : 0 < h) :
    (homeomorphUnitSphereProd ℂ)
      ⟨radialParameter p (u, h), by simpa using radialParameter_ne_zero p u h hh⟩ =
        (((poleCoordinateHomeomorph p).symm u).val, (⟨h, hh⟩ : Ioi (0 : ℝ))) := by
  change (homeomorphUnitSphereProd ℂ) ((homeomorphUnitSphereProd ℂ).symm
    (((poleCoordinateHomeomorph p).symm u).val, (⟨h, hh⟩ : Ioi (0 : ℝ)))) = _
  exact (homeomorphUnitSphereProd ℂ).apply_symm_apply _

theorem radialParameter_direction (p : Circle) (u h : ℝ) (hh : 0 < h) :
    unitDirection (radialParameter p (u, h)) (radialParameter_ne_zero p u h hh) =
      ((poleCoordinateHomeomorph p).symm u).val :=
  congrArg Prod.fst (radialParameter_polar p u h hh)

/-- The actual radial image; its direction coordinate is the original circle
coordinate, not a label chosen from the wanted genus event. -/
def radialSector (p : Circle) (r : ℝ) (J : Set ℝ) : Set ℂ :=
  radialParameter p '' (J ×ˢ Ioo 0 r)

theorem mem_radialSector_iff (p : Circle) (r : ℝ) (J : Set ℝ) (z : ℂ) :
    z ∈ radialSector p r J ↔ ∃ hz : z ≠ 0, ‖z‖ < r ∧
      ∃ hd : unitDirection z hz ≠ p,
        poleCoordinateHomeomorph p ⟨unitDirection z hz, hd⟩ ∈ J := by
  constructor
  · rintro ⟨⟨u, h⟩, ⟨hu, hh⟩, rfl⟩
    let hz := radialParameter_ne_zero p u h hh.1
    have hdir := radialParameter_direction p u h hh.1
    have hd : unitDirection (radialParameter p (u, h)) hz ≠ p := by
      rw [hdir]
      exact ((poleCoordinateHomeomorph p).symm u).property
    refine ⟨hz, ?_, hd, ?_⟩
    · rw [radialParameter_norm, abs_of_pos hh.1]
      exact hh.2
    · have he : (⟨unitDirection (radialParameter p (u, h)) hz, hd⟩ : PuncturedAt p) =
          (poleCoordinateHomeomorph p).symm u := Subtype.ext hdir
      rw [he, Homeomorph.apply_symm_apply]
      exact hu
  · rintro ⟨hz, hr, hd, hJ⟩
    let d : PuncturedAt p := ⟨unitDirection z hz, hd⟩
    refine ⟨(poleCoordinateHomeomorph p d, ‖z‖), ⟨hJ, norm_pos_iff.mpr hz, hr⟩, ?_⟩
    change ‖z‖ • (((poleCoordinateHomeomorph p).symm (poleCoordinateHomeomorph p d)).val : ℂ) = z
    rw [Homeomorph.symm_apply_apply]
    exact unitDirection_graph z hz

theorem radialSector_pathConnected (p : Circle) {r : ℝ} (hr : 0 < r)
    {J : Set ℝ} (hJ : IsPathConnected J) : IsPathConnected (radialSector p r J) := by
  have hi : IsPathConnected (Ioo (0 : ℝ) r) :=
    (convex_Ioo (0 : ℝ) r).isPathConnected (nonempty_Ioo.mpr hr)
  exact (hJ.prod hi).image (continuous_radialParameter p)

end WP.V5.Local.ConformalWitness.RootSectors
