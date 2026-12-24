import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspQParam

/-! The local density at a regular point is obtained by choosing any local inverse. -/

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

def AdmitsLift (Λ : Model d → X → Set ℂ) (L : Model d × ℂ → X)
    (u : Model d × ℂ) : Prop :=
  ∃ a, ∀ᶠ y in 𝓝 u, RegularMap a y ∧ a y ∈ Λ y.1 (L y)

open Classical in
def selectedLog (Λ : Model d → X → Set ℂ) (L : Model d × ℂ → X)
    (p : Model d × ℂ) : ℝ :=
  if h : AdmitsLift Λ L p then poincareLog h.choose p else 0

theorem log_independent (ho : ∀ᶠ x in 𝓝 u.1, SingleOrbit Γ Λ x)
    (ha : ∀ᶠ y in 𝓝 u, RegularMap a y ∧ a y ∈ Λ y.1 (L y))
    (hb : ∀ᶠ y in 𝓝 u, RegularMap b y ∧ b y ∈ Λ y.1 (L y)) :
    poincareLog a u = poincareLog b u := by
  have hr : fibreDerivative (d := d) id u = 1 := by
    rw [fibreDerivative, fderiv_id]
    rfl
  have he := local_density (F := id) (L := L) (H := L) (f := poincareLog a)
    (g := poincareLog b) (fun _ => rfl) analyticAt_id ho EventuallyEq.rfl
    ⟨a, EventuallyEq.rfl, ha⟩ ⟨b, EventuallyEq.rfl, hb⟩
  rw [hr, map_one, mul_one] at he
  exact Real.exp_injective he

theorem selected_lift (ho : ∀ᶠ x in 𝓝 u.1, SingleOrbit Γ Λ x)
    (h : AdmitsLift Λ L u) : LocalLift Λ L (selectedLog Λ L) u := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_, ha⟩
  filter_upwards [ha.eventually_nhds, (continuous_fst.tendsto u).eventually ho.eventually_nhds]
    with y hy hy'
  have ht : AdmitsLift Λ L y := ⟨a, hy⟩
  rw [selectedLog, dite_eq_left ht]
  exact log_independent hy' ht.choose_spec hy

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
