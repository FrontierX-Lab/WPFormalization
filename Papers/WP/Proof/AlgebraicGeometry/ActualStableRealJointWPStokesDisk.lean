import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesLimit

/-! Stokes on a disk with one puncture, using its positive annular period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

variable {w : ℂ → ℝ} {b : Ω}

local notation "A" n:max => annulus ((n : ℝ) + 1)

theorem punctured (hw : Test w) (h : w =ᶠ[𝓝 (0 : ℂ)] 1)
    (hb : ∀ z ∈ tsupport w, z ≠ 0 → ContDiffAt ℝ ∞ b z)
    (hi : Integrable (fun z => w z * curl b z)) {r c : ℝ} (hr : 0 < r)
    (hc : Tendsto (fun n : ℕ => ∫ z in ball (0 : ℂ) r, exterior (A n) b z) atTop (𝓝 c)) :
    (∫ z, w z * curl b z) = -((∫ z, exterior w b z) + c) := by
  have hv : Integrable (exterior w b) := by
    apply exterior_int hw
    intro z hz
    by_cases he : z = 0
    · subst z
      exact Or.inr ⟨1, h⟩
    exact Or.inl (hb z hz he)
  refine tendsto_nhds_unique (cut_limit hi)
    ((tendsto_const_nhds.add hc).neg.congr' ?_)
  filter_upwards [edge hw h b hr] with n hn
  obtain ⟨hm, he⟩ := masked hw hb hi n
  rw [he]
  congr 1
  have hm' : Integrable ((ball (0 : ℂ) r).indicator (exterior (A n) b)) := by
    apply (hm.sub hv).congr
    filter_upwards with z
    rw [Pi.sub_apply, hn]
    exact add_sub_cancel_left _ _
  rw [hn, integral_add hv hm', integral_indicator measurableSet_ball]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
