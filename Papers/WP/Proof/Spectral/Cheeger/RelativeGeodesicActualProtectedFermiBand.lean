import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiParallelCompression

/-! A single interior physical parallel has a whole protected open band. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- Full containment of one actual Fermi parallel in an open set gives
a genuine two-sided open radial band with the same containment. -/
theorem exists_actual_open_protected_fermi_band
    (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (R ρ : ℝ) (hR : |R| < ρ) (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (hTrack : ∀ s : ℝ, OrbitSurface.projection Γ (conjugator γ hγ • fermiPoint R s) ∈ U) :
    ∃ lo hi : ℝ, -ρ < lo ∧ hi < ρ ∧ R ∈ Ioo lo hi ∧
      ∀ r ∈ Ioo lo hi, ∀ s : ℝ, OrbitSurface.projection Γ (conjugator γ hγ • fermiPoint r s) ∈ U := by
  let V : Set ℝ := {r | |r| < ρ ∧ ∀ s, actualFermiCylinder Γ γ hγ (r,s) ∈ U}
  have hV : IsOpen V := isOpen_actualFermiRadialSet Γ γ hγ ρ U hU
  have hRV : R ∈ V := by
    refine ⟨hR,fun t => ?_⟩
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [actualFermiCylinder_apply]
    exact hTrack s
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hV R hRV
  let d := min ε ((ρ-|R|)/2)
  have hd : 0 < d := lt_min hε (half_pos (sub_pos.mpr hR))
  have hd₁ : d ≤ ε := min_le_left _ _
  have hd₂ : d ≤ (ρ-|R|)/2 := min_le_right _ _
  have hLower : -ρ < R-d := by linarith only [neg_le_abs R,hd₂,hR]
  have hUpper : R+d < ρ := by linarith only [le_abs_self R,hd₂,hR]
  refine ⟨R-d,R+d,hLower,hUpper,⟨sub_lt_self _ hd,lt_add_of_pos_right _ hd⟩,?_⟩
  intro r hr s
  have hrV : r ∈ V := by
    apply hBall
    rw [mem_ball,Real.dist_eq]
    apply (abs_lt.mpr ⟨?_,?_⟩).trans_le hd₁
    · linarith only [hr.1]
    · linarith only [hr.2]
  have he := hrV.2 (s : AddCircle (translationLength (γ : SL(2, ℝ))))
  rw [actualFermiCylinder_apply] at he
  exact he

end WP.Spectral.RelativeGeodesic
