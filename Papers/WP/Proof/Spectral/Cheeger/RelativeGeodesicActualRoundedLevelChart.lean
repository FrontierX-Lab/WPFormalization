import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothFermiGerm
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRoundedLevelCharts

/-! The rounded chart on its literal upper-half-plane lift. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter _root_.Topology
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Stage1.FermiCollar

/-- The same arctangent and signed rotation appearing in the physical
corner chart, followed by the genuine Fermi lift. -/
def actualAlignedCornerLift (A : SL(2, ℝ)) (ell r σ ρ τ : ℝ) (g : ℝ → ℝ)
    (q : ℝ × ℝ) : ℍ :=
  let d := r + ρ * Real.arctan ((q.2 + q.1) / 2)
  let v := g d + ρ * Real.arctan (τ * ((q.2 - q.1) / 2))
  A • fermiPoint (σ * d) (ell * v)

private def alignedCornerLiftCoordinates (r σ ρ τ : ℝ) (g : ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ × ℝ :=
  let d := r + ρ * Real.arctan ((q.2 + q.1) / 2)
  (σ * d, g d + ρ * Real.arctan (τ * ((q.2 - q.1) / 2)))

private theorem contDiff_alignedCornerLiftCoordinates (r σ ρ τ : ℝ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (alignedCornerLiftCoordinates r σ ρ τ g) := by
  let d (q : ℝ × ℝ) := r + ρ * Real.arctan ((q.2 + q.1) / 2)
  let a (q : ℝ × ℝ) := τ * ((q.2 - q.1) / 2)
  let v (q : ℝ × ℝ) := g (d q) + ρ * Real.arctan (a q)
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (q.2 + q.1) / 2) :=
    (contDiff_snd.add contDiff_fst).div_const 2
  have hB : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (q.2 - q.1) / 2) :=
    (contDiff_snd.sub contDiff_fst).div_const 2
  have hD : ContDiff ℝ (⊤ : ℕ∞) d := contDiff_const.add
    (contDiff_const.mul (Real.contDiff_arctan.comp hA))
  have hAng : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_const.mul hB
  have hV : ContDiff ℝ (⊤ : ℕ∞) v := (hg.comp hD).add
    (contDiff_const.mul (Real.contDiff_arctan.comp hAng))
  change ContDiff ℝ (⊤ : ℕ∞) (fun q => (σ * d q, v q))
  exact (contDiff_const.mul hD).prodMk hV

theorem contDiff_actualAlignedCornerLift (A : SL(2, ℝ)) (ell r σ ρ τ : ℝ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q => (actualAlignedCornerLift A ell r σ ρ τ g q : ℂ)) := by
  have h := (contDiff_actual_fermi_lift A ell).comp
    (contDiff_alignedCornerLiftCoordinates r σ ρ τ hg)
  exact h

/-- On the actual upstairs surface the aligned corner chart is smooth
and has a smooth local inverse at every image point. -/
theorem actual_aligned_corner_lift_smooth_inverse
    (A : SL(2, ℝ)) (ell r σ ρ τ : ℝ) (hEll : ell ≠ 0)
    (hσ : σ * σ = 1) (hρ : 0 < ρ) (hτ : τ * τ = 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q => (actualAlignedCornerLift A ell r σ ρ τ g q : ℂ)) ∧
      ∃ G : ℂ → ℝ × ℝ, ∀ q,
        G (actualAlignedCornerLift A ell r σ ρ τ g q : ℂ) = q ∧
          ContDiffAt ℝ (⊤ : ℕ∞) G (actualAlignedCornerLift A ell r σ ρ τ g q : ℂ) := by
  let F := actualAlignedCornerLift A ell r σ ρ τ g
  let a := alignedCornerLiftCoordinates r σ ρ τ g
  obtain ⟨b, hb⟩ := aligned_corner_parameter_has_smooth_inverse hg r σ ρ τ hσ hρ hτ
  obtain ⟨χ, hχ, hχS⟩ := actual_fermi_lift_smooth_inverse A ell hEll
  refine ⟨contDiff_actualAlignedCornerLift A ell r σ ρ τ hg, b ∘ χ, ?_⟩
  intro q
  have hχq : χ (F q : ℂ) = a q := hχ (a q)
  have hbq : b (a q) = q ∧ ContDiffAt ℝ (⊤ : ℕ∞) b (a q) := hb q
  constructor
  · change b (χ (F q : ℂ)) = q
    rw [hχq]
    exact hbq.1
  · have hB : ContDiffAt ℝ (⊤ : ℕ∞) b (χ (F q : ℂ)) := hχq.symm ▸ hbq.2
    exact hB.comp (F q : ℂ) (hχS (F q))

/-- At every point of the literal corner chart the new signed graph has
a smooth, noncritical defining function in ambient complex coordinates. -/
theorem actual_rounded_corner_signed_level
    (A : SL(2, ℝ)) (ell r σ ρ τ ε : ℝ) (hEll : ell ≠ 0)
    (hσ : σ * σ = 1) (hρ : 0 < ρ) (hτ : τ * τ = 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (above : Bool) :
    let F (q : ℝ × ℝ) := (actualAlignedCornerLift A ell r σ ρ τ g q : ℂ)
    ∃ u : ℂ → ℝ, ∀ q,
      ContDiffAt ℝ (⊤ : ℕ∞) u (F q) ∧ fderiv ℝ u (F q) ≠ 0 ∧
        (0 < u (F q) ↔ q ∈ cornerSide above (roundedCorner ε)) ∧
        (u (F q) = 0 ↔ q.2 = roundedCorner ε q.1) := by
  let F (q : ℝ × ℝ) := (actualAlignedCornerLift A ell r σ ρ τ g q : ℂ)
  have hCert : ContDiff ℝ (⊤ : ℕ∞) F ∧ ∃ G : ℂ → ℝ × ℝ,
      ∀ q, G (F q) = q ∧ ContDiffAt ℝ (⊤ : ℕ∞) G (F q) :=
    actual_aligned_corner_lift_smooth_inverse A ell r σ ρ τ hEll hσ hρ hτ hg
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hCert.1
  obtain ⟨G, hG⟩ := hCert.2
  let v (z : ℂ) := (G z).2 - roundedCorner ε (G z).1
  have hV (q : ℝ × ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) v (F q) ∧ fderiv ℝ v (F q) ≠ 0 ∧
      v (F q) = q.2 - roundedCorner ε q.1 :=
    roundedCorner_regular_level_in_smooth_coordinates (F := F) (G := G) ε
      (hF.differentiable (by simp) q) (hG q).2 (Eventually.of_forall fun s => (hG s).1)
  cases above
  · refine ⟨-v, fun q => ⟨(hV q).1.neg, ?_, ?_, ?_⟩⟩
    · rw [fderiv_neg]
      exact neg_ne_zero.mpr (hV q).2.1
    · change 0 < -v (F q) ↔ q.2 < roundedCorner ε q.1
      rw [(hV q).2.2]
      constructor <;> intro h <;> linarith
    · change -(v (F q)) = 0 ↔ _
      rw [neg_eq_zero, (hV q).2.2, sub_eq_zero]
  · refine ⟨v, fun q => ⟨(hV q).1, (hV q).2.1, ?_, ?_⟩⟩
    · change 0 < v (F q) ↔ roundedCorner ε q.1 < q.2
      rw [(hV q).2.2, sub_pos]
    · rw [(hV q).2.2, sub_eq_zero]

end WP.Spectral.RelativeGeodesic
