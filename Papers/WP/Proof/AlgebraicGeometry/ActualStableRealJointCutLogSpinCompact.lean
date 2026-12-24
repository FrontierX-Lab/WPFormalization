import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogSpin

/-! Compare the shrinking annuli with the logarithmic height at the collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge



open Boundary Pieces Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves Physical.Liouville
open scoped Real
variable {g n : ℕ} {hr : 2 < 2 * g + n} {i : Index (families hr)}
    {N : Scalar hr 0} {x : RealModel (WP.dimension g n)}
    {ρ : RealModel (WP.dimension g n) → ℝ}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel d₀
local notation "J" => SmoothCurves.rotation d₀

def SpinOn (N : Scalar hr 0) (i : Index (families hr))
    (ρ : V → ℝ) (S : Set V) (R : ℝ) :=
  ∃ b : V → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧
    ∀ x ∈ S ∩ smoothOpen hr i, ∀ Q A B, Controlled (spinEnergy N i ρ x) R Q →
      Controlled (spinEnergy N i ρ x) R A → Controlled (spinEnergy N i ρ x) R B →
      ‖localizedMass Q A B‖ ≤ b x

theorem spin_compact {S : Set (RealModel (WP.dimension g n))} (hc : IsCompact S)
    {R : ℝ} (h : ∀ p ∈ S, SpinMajorant N i ρ p R) : SpinOn N i ρ S R := by
  classical
  have he (p : S) : ∃ b : V → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧ ∀ᶠ y in 𝓝 p.val,
      y ∈ smoothOpen hr i → ∀ Q A B, Controlled (spinEnergy N i ρ y) R Q →
        Controlled (spinEnergy N i ρ y) R A → Controlled (spinEnergy N i ρ y) R B →
        ‖localizedMass Q A B‖ ≤ b y := by
    obtain ⟨b,U,ho,hp,hb,hd⟩ := h p p.property
    have hs := (ho.inter (smooth_open hr i)).measurableSet
    refine ⟨_,(integrable_indicator_iff hs).mpr hb.norm,
      indicator_nonneg (fun _ _ => norm_nonneg _),?_⟩
    filter_upwards [ho.mem_nhds hp] with y hy hx Q A B hQ hA hB
    rw [indicator_of_mem (show y ∈ U ∩ smoothOpen hr i from ⟨hy,hx⟩)]
    exact (hd y ⟨hy,hx⟩ Q A B hQ hA hB).trans (le_abs_self _)
  choose b hi hn hh using he
  obtain ⟨t,ht⟩ := hc.elim_nhds_subcover' _ fun y hy => hh ⟨y,hy⟩
  refine ⟨fun y => ∑ p ∈ t, b p y,integrable_finsetSum _ fun p _ => hi p,
    fun y => Finset.sum_nonneg fun p _ => hn p y,?_⟩
  intro y hy Q A B hQ hA hB
  obtain ⟨p,hp⟩ := mem_iUnion.mp (ht hy.1)
  obtain ⟨hp,hpy⟩ := mem_iUnion.mp hp
  exact (hpy hy.2 Q A B hQ hA hB).trans
    (Finset.single_le_sum (f := fun p => b p y) (fun p _ => hn p y) hp)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
