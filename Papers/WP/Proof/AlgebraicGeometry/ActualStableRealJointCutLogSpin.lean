import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogLocalMajorant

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

def spinEnergy (N : Scalar hr 0) (i : Index (families hr)) (ρ : V → ℝ) (x u : V) :=
  max (energy N i ρ x u) (energy N i ρ x (J u))

def SpinMajorant (N : Scalar hr 0) (i : Index (families hr))
    (ρ : V → ℝ) (p : V) (R : ℝ) :=
  ∃ b : V → ℝ, ∃ U : Set V, IsOpen U ∧ p ∈ U ∧ IntegrableOn b (U ∩ smoothOpen hr i) ∧
    ∀ x ∈ U ∩ smoothOpen hr i, ∀ Q A B, Controlled (spinEnergy N i ρ x) R Q →
      Controlled (spinEnergy N i ρ x) R A → Controlled (spinEnergy N i ρ x) R B →
      ‖localizedMass Q A B‖ ≤ b x

theorem spin_majorant {p : RealModel (WP.dimension g n)} (h : p ∈ (charts hr).C.chart i)
    (hN : GoodPotential hr N) {R : ℝ} (hR : 0 ≤ R)
    {s : V → ℝ} {B : ℝ}
    (hs : ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → DominatedAt ρ x s B) :
    SpinMajorant N i ρ p R := by
  obtain ⟨D,hd⟩ := hN.2 i p h
  let M := totalCost d₀ R
  have hm : 0 ≤ M := by unfold M totalCost; positivity
  let f := combined D M (N.value i) s
  have hf : ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i →
      ‖f x‖ ≤ ‖4 * π * M‖ * ((2 * D + 1) ^ 2 / 2 + B) ∧ ContDiffAt ℝ ∞ f x ∧
        ∀ u, planeTrace f u (J u) x ≤ 0 := by
    filter_upwards [hs,hd] with x ht hx hu
    exact ⟨combined_bound (hx hu) (ht hu).1, combined_smooth (N.smooth i x hu)
      (ht hu).2.1 D M, fun u => (energy_trace hu (hN.1 i x hu) hm (hx hu) (ht hu) u).1⟩
  obtain ⟨U,ho,hu,hi⟩ := bounded_top hr i p h f hf
  obtain ⟨T,ht,ht',htp⟩ := _root_.mem_nhds_iff.mp (hs.and hd)
  refine ⟨_,U ∩ T,ho.inter ht',⟨hu,htp⟩,((hi.mono_set
    (show U ∩ T ∩ smoothOpen hr i ⊆ U ∩ smoothOpen hr i from fun _ hx =>
      ⟨hx.1.1,hx.2⟩)).const_mul (densityConstant d₀)).const_mul (coefficientMass d₀),?_⟩
  intro y hy Q A C hQ hA hC
  obtain ⟨hs',hd'⟩ := ht hy.1.2
  have hp := hN.1 i y hy.2
  have hrot := scalar_rotate (combined_smooth (N.smooth i y hy.2) (hs' hy.2).2.1 D M)
  have hpos (u : V) : 0 ≤ spinEnergy N i ρ y u :=
    le_max_of_le_left ((sq_nonneg _).trans ((energy_control hy.2 hp ρ).1 u))
  refine mass_bound hpos hR hQ hA hC hrot ?_
  intro u
  have hD := energy_trace hy.2 hp hm (hd' hy.2) (hs' hy.2)
  rw [spinEnergy,mul_max_of_nonneg _ _ hm]
  exact max_le (hD u).2 ((hD (J u)).2.trans_eq (hrot u (J u)))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
