import Papers.WP.Proof.Topology.Clutching.CircleWindingNormalization

noncomputable section
namespace WP.CircleLift
open Set Topology
open scoped unitInterval

/-- Linear interpolation of the actual real covering lift gives an explicit homotopy,
relative to both loop endpoints, to the loop with the same covering winding. -/
def windingNormalHomotopy (γ : Path (1 : Circle) 1) :
    γ.Homotopy (turnLoop (winding γ)) where
  toFun p := Circle.exp ((1 - (p.1 : ℝ)) * angleLift γ p.2 +
    (p.1 : ℝ) * ((winding γ : ℝ) * (2 * Real.pi) * (p.2 : ℝ)))
  continuous_toFun := Circle.exp.continuous.comp
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((angleLift γ).continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
  map_zero_left t := by simpa using angleLift_lifts γ t
  map_one_left t := by simp [turnLoop]
  prop' s t ht := by
    rcases ht with ht | ht
    · subst t
      simp [angleLift_zero]
    · have ht' : t = 1 := ht
      subst t
      change Circle.exp ((1-(s:ℝ))*angleLift γ 1 +
        (s:ℝ)*((winding γ:ℝ)*(2*Real.pi)*(1:ℝ))) = γ 1
      rw [angleLift_endpoint_eq]
      have he : (1-(s:ℝ))*((winding γ:ℝ)*(2*Real.pi)) +
          (s:ℝ)*((winding γ:ℝ)*(2*Real.pi)*(1:ℝ)) =
            (winding γ:ℝ)*(2*Real.pi) := by ring
      simpa only [he,Path.target] using
        Circle.exp_int_mul_two_pi (winding γ)

theorem homotopic_turnLoop_winding (γ : Path (1 : Circle) 1) :
    γ.Homotopic (turnLoop (winding γ)) := ⟨windingNormalHomotopy γ⟩

/-- Winding is a complete invariant of genuine based-circle homotopy classes. -/
theorem winding_eq_iff_homotopic (γ δ : Path (1 : Circle) 1) :
    winding γ = winding δ ↔ γ.Homotopic δ := by
  constructor
  · intro h
    have hγ := homotopic_turnLoop_winding γ
    rw [h] at hγ
    exact hγ.trans (homotopic_turnLoop_winding δ).symm
  · exact winding_homotopic

theorem winding_zero_iff_nullhomotopic (γ : Path (1 : Circle) 1) :
    winding γ = 0 ↔ γ.Homotopic (Path.refl 1) := by
  rw [← winding_refl, winding_eq_iff_homotopic]

end WP.CircleLift
