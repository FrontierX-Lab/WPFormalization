import Papers.WP.Proof.Analysis.Painleve.GermPathDerivatives
import Papers.WP.Proof.Analysis.Painleve.PainleveMirrorAlgebra
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set Filter
open scoped Topology

/-- The actual normalized PI energy of a regular continuation germ. -/
def energyValue (g : SolutionGerm) : ℂ := PainleveMirror.energy g.point (value g) (slope g)

/-- The exact energy differential holds along an actual regular continuation,
including one-sided parameter endpoints. -/
theorem hasDerivWithinAt_energy_comp {Γ : ℝ → SolutionGerm} {S : Set ℝ} {t : ℝ} {d : ℂ}
    (hΓ : ContinuousWithinAt Γ S t) (hreg : Regular (Γ t))
    (hbase : HasDerivWithinAt (fun a => (Γ a).point) d S t) :
    HasDerivWithinAt (fun a => energyValue (Γ a)) (12 * value (Γ t) * d) S t := by
  have hu := hasDerivWithinAt_value_comp hΓ hreg hbase
  have hv := hasDerivWithinAt_slope_comp hΓ hreg hbase
  have hd := ((hv.pow 2).sub ((hu.pow 3).const_mul 4)).add
    ((hbase.mul hu).const_mul 12)
  convert hd using 1
  · funext a
    simp only [energyValue, PainleveMirror.energy, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · norm_num
    ring

/-- An actual regular PI lift along a real curve of speed at most D has energy
variation at most 12 A D times its parameter distance. This derives the estimate
from the original equation and actual continuation-space topology. -/
theorem energy_sub_bound {Γ : ℝ → SolutionGerm} {S : Set ℝ} {d : ℝ → ℂ} {A D : ℝ}
    (hS : Convex ℝ S) (hΓ : ContinuousOn Γ S) (hreg : ∀ t ∈ S, Regular (Γ t))
    (hbase : ∀ t ∈ S, HasDerivWithinAt (fun a => (Γ a).point) (d t) S t)
    (hvalue : ∀ t ∈ S, ‖value (Γ t)‖ ≤ A) (hspeed : ∀ t ∈ S, ‖d t‖ ≤ D)
    {a b : ℝ} (ha : a∈S) (hb : b∈S) :
    ‖energyValue (Γ b)-energyValue (Γ a)‖ ≤ 12*A*D*‖b-a‖ := by
  have hA : 0≤A := (norm_nonneg _).trans (hvalue a ha)
  apply hS.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => hasDerivWithinAt_energy_comp (hΓ t ht) (hreg t ht) (hbase t ht)) _ ha hb
  intro t ht
  simp only [norm_mul]
  norm_num only [Complex.norm_ofNat]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hvalue t ht) (by norm_num))
    (hspeed t ht) (norm_nonneg _) (by positivity)

theorem energy_bound {Γ : ℝ → SolutionGerm} {S : Set ℝ} {d : ℝ → ℂ} {A D : ℝ}
    (hS : Convex ℝ S) (hΓ : ContinuousOn Γ S) (hreg : ∀ t ∈ S, Regular (Γ t))
    (hbase : ∀ t ∈ S, HasDerivWithinAt (fun a => (Γ a).point) (d t) S t)
    (hvalue : ∀ t ∈ S, ‖value (Γ t)‖ ≤ A) (hspeed : ∀ t ∈ S, ‖d t‖ ≤ D)
    {a b : ℝ} (ha : a∈S) (hb : b∈S) :
    ‖energyValue (Γ b)‖ ≤ ‖energyValue (Γ a)‖ + 12*A*D*‖b-a‖ := by
  have h := energy_sub_bound hS hΓ hreg hbase hvalue hspeed ha hb
  have ht := norm_le_norm_add_norm_sub (energyValue (Γ a)) (energyValue (Γ b))
  rw [norm_sub_rev] at ht
  linarith

/-- Bounded actual values, locations and energy bound the actual derivative;
this is the finite-state estimate needed for bounded continuation. -/
theorem slope_square_bound {g : SolutionGerm} {A B H : ℝ}
    (ha : ‖value g‖≤A) (hb : ‖g.point‖≤B) (he : ‖energyValue g‖≤H) :
    ‖slope g‖^2 ≤ H+4*A^3+12*B*A := by
  have hA : 0≤A := (norm_nonneg _).trans ha
  have hB : 0≤B := (norm_nonneg _).trans hb
  have hid : slope g ^ 2 = energyValue g + 4*value g^3 - 12*g.point*value g := by
    unfold energyValue PainleveMirror.energy
    ring
  calc
    _ = ‖slope g^2‖ := (norm_pow _ _).symm
    _ = ‖energyValue g + 4*value g^3 - 12*g.point*value g‖ := by rw [hid]
    _ ≤ ‖energyValue g‖ + ‖4*value g^3‖ + ‖12*g.point*value g‖ := by
      have h₁ := norm_add_le (energyValue g) (4*value g^3)
      have h₂ := norm_sub_le (energyValue g + 4*value g^3) (12*g.point*value g)
      linarith
    _ = ‖energyValue g‖ + 4*‖value g‖^3 + 12*‖g.point‖*‖value g‖ := by
      simp only [norm_mul, norm_pow]
      norm_num
    _ ≤ _ := by gcongr

end WP.Analysis.PainleveGerms.SolutionGerm
