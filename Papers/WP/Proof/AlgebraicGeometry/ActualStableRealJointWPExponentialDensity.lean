import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPExponentialLift

/-! The selected density is the standard cusp metric near a filled parabolic end. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Spectral.FilledWeightCocycle
variable {d : ℕ} {u : Model d × ℂ} {a b : Model d × ℂ → ℂ}
    {F : Model d × ℂ → Model d × ℂ}

variable {X : Type} {L H : Model d × ℂ → X} {Γ : Model d → Set SL₂}
  {Λ : Model d → X → Set ℂ} {f g : Model d × ℂ → ℝ}

open Function.Periodic
open scoped UpperHalfPlane

def AdmitsCusp (Λ : Model d → X → Set ℂ) (L : Model d × ℂ → X) (u : Model d × ℂ) : Prop :=
  Λ u.1 (L u) = ∅ ∧
  ∃ (Q : ℂ → ℂ) (P : SL₂) (t : ℝ), CuspCoordinate Q u.2 ∧ 0 < t ∧
    ∀ᶠ w in 𝓝[≠] u.2, AdmitsLift Λ L (u.1, w) ∧
      ∀ v : ℍ, qParam t v = Q w → ↑(P • v) ∈ Λ u.1 (L (u.1, w))

theorem cusp_value {x : Model d} {z : ℂ} {t : ℝ} {Q : ℂ → ℂ} {P : SL₂}
    (ho : SingleOrbit Γ Λ x) (hp : 0 < t) (hd : AnalyticAt ℂ Q z) (hu : Q z ≠ 0)
    (ht : ‖Q z‖ < 1) (hn : deriv Q z ≠ 0) (h : AdmitsLift Λ L (x, z))
    (he : ∀ᶠ w in 𝓝 z, ∀ v : ℍ, qParam t v = Q w → ↑(P • v) ∈ Λ x (L (x, w))) :
    selectedLog Λ L (x, z) = cuspLog Q z := by
  obtain ⟨b, hb, hk⟩ := q_branch_frame P hp hd hu ht hn
  let a := h.choose
  have ha := h.choose_spec
  rw [selectedLog, dite_eq_left h]
  apply fibre_density (fibreMap a (x, z)) b ha.self_of_nhds.1.pull hb ho.1
  have hy : Tendsto (fun w => (x, w)) (𝓝 z) (𝓝 (x, z)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [hk, he, hy.eventually ha] with w hw hw' hs
  obtain ⟨hf, hm, v, hv, hv'⟩ := hw
  refine ⟨hs.1.2.2.1, hf, hm, ho.2 _ _ hs.2 _ ?_⟩
  rw [hv']
  exact hw' v hv

theorem selected_cusp (ho : SingleOrbit Γ Λ u.1)
    (h : AdmitsCusp Λ L u) : CompleteCusp (fun z => selectedLog Λ L (u.1, z)) u.2 := by
  obtain ⟨he, Q, P, t, hq, hp, hd⟩ := h
  have hn : ¬ AdmitsLift Λ L u := by
    rintro ⟨a, ha⟩
    have hm := ha.self_of_nhds.2
    rw [he] at hm
    exact hm
  refine ⟨?_, Q, hq, ?_⟩
  · change selectedLog Λ L u = 0
    rw [selectedLog, dite_eq_right hn]
  have ht := hq.1.continuousAt.tendsto.norm
  rw [hq.2.1, norm_zero] at ht
  have hh : ∀ᶠ w in 𝓝[≠] u.2, AnalyticAt ℂ Q w ∧ deriv Q w ≠ 0 ∧ ‖Q w‖ < 1 :=
    (hq.1.eventually_analyticAt.and ((hq.1.deriv.continuousAt.eventually_ne hq.2.2).and
      (ht.eventually (Iio_mem_nhds zero_lt_one)))).filter_mono nhdsWithin_le_nhds
  have hd' := (eventually_nhdsWithin_iff.mp hd).eventually_nhds
  filter_upwards [hh, hq.ne_zero, hd'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin, hd]
    with w hw hw' h₁ h₂ h₃
  apply cusp_value (P := P) ho hp hw.1 hw' hw.2.2 hw.2.1 h₃.1
  filter_upwards [h₁, isOpen_compl_singleton.eventually_mem h₂] with v hv hu
  exact (hv hu).2

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
