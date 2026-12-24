import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHeightEnergy

/-! Uniform integrable bound for a proper height and smooth cutoffs. -/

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

def LocalHeightMajorant (N : Scalar hr 0) (i : Index (families hr))
    (ρ : V → ℝ) (p : V) (R : ℝ) :=
  ∃ b : V → ℝ, ∃ U : Set V, IsOpen U ∧ p ∈ U ∧ IntegrableOn b (U ∩ smoothOpen hr i) ∧
    ∀ x ∈ U ∩ smoothOpen hr i, ∀ Q A B, Controlled (heightEnergy N i ρ x) R Q →
      Controlled (heightEnergy N i ρ x) R A → Controlled (heightEnergy N i ρ x) R B →
      ‖localizedMass Q A B‖ ≤ b x

theorem local_height_majorant {p : RealModel (WP.dimension g n)} (h : p ∈ (charts hr).C.chart i)
    (hN : GoodPotential hr N) {R : ℝ} (hR : 0 ≤ R)
    {s : V → ℝ} {B : ℝ}
    (hs : ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → StrictHeight ρ x s B) :
    LocalHeightMajorant N i ρ p R := by
  obtain ⟨D,hd⟩ := hN.2 i p h
  let M := totalCost d₀ R
  have hm : 0 ≤ M := by unfold M totalCost; positivity
  let f := combined D M (N.value i) s
  have hf : ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i →
      ‖f x‖ ≤ ‖4 * π * M‖ * ((2 * D + 1) ^ 2 / 2 + B) ∧ ContDiffAt ℝ ∞ f x ∧
        ∀ u, planeTrace f u (J u) x ≤ 0 := by
    filter_upwards [hs,hd] with x ht hx hu
    exact ⟨combined_bound (hx hu) (ht hu).1, combined_smooth (N.smooth i x hu)
      (ht hu).2.1 D M, fun u => (heightEnergy_trace hu (hN.1 i x hu) hm (hx hu) (ht hu) u).1⟩
  obtain ⟨U,ho,hu,hi⟩ := bounded_top hr i p h f hf
  obtain ⟨T,ht,ht',htp⟩ := _root_.mem_nhds_iff.mp (hs.and hd)
  refine ⟨_,U ∩ T,ho.inter ht',⟨hu,htp⟩,((hi.mono_set
    (show U ∩ T ∩ smoothOpen hr i ⊆ U ∩ smoothOpen hr i from fun _ hx =>
      ⟨hx.1.1,hx.2⟩)).const_mul (densityConstant d₀)).const_mul (coefficientMass d₀),?_⟩
  intro y hy Q A C hQ hA hC
  obtain ⟨hs',hd'⟩ := ht hy.1.2
  have hp := hN.1 i y hy.2
  exact mass_bound (fun u => (sq_nonneg _).trans ((heightEnergy_control hy.2 hp ρ).1 u))
    hR hQ hA hC (scalar_rotate (combined_smooth (N.smooth i y hy.2) (hs' hy.2).2.1 D M))
    (fun u => (heightEnergy_trace hy.2 hp hm (hd' hy.2) (hs' hy.2) u).2)

def HeightOnSet (N : Scalar hr 0) (i : Index (families hr))
    (ρ : V → ℝ) (S : Set V) (R : ℝ) :=
  ∃ b : V → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧
    ∀ x ∈ S ∩ smoothOpen hr i, ∀ Q A B, Controlled (heightEnergy N i ρ x) R Q →
      Controlled (heightEnergy N i ρ x) R A → Controlled (heightEnergy N i ρ x) R B →
      ‖localizedMass Q A B‖ ≤ b x

theorem compact_height_majorant {S : Set (RealModel (WP.dimension g n))} (hc : IsCompact S)
    {R : ℝ} (h : ∀ p ∈ S, LocalHeightMajorant N i ρ p R) : HeightOnSet N i ρ S R := by
  classical
  have he (p : S) : ∃ b : V → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧ ∀ᶠ y in 𝓝 p.val,
      y ∈ smoothOpen hr i → ∀ Q A B, Controlled (heightEnergy N i ρ y) R Q →
        Controlled (heightEnergy N i ρ y) R A → Controlled (heightEnergy N i ρ y) R B →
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
