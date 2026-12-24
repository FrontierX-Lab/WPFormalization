import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLocalVolume
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPairingIdentity
import Papers.WP.Proof.External.WeilPeterssonGeometry

/-! Use a single family of actual intersections with local measure comparisons.
Neither the physical charts nor the geometric intersection identities are supplied here. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

open MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows

variable {N : ℕ} (U : (domains hr).FiniteCover N)
local notation "V" => RealModel (WP.dimension g n)

open Set

def ChartApproximation {Q : Type} [MeasurableSpace Q] (ν : Measure Q) (L : Fin n → ℝ) : Prop :=
  ∃ (M : ℕ) (W : (domains hr).FiniteCover M)
    (w : FormTwo hr) (_ : CuspLaw hr w) (Ω : ℕ → FormTwo hr)
    (_ : ∀ j, SliceLaw hr w (Ω j) L) (π : Fin M → V → Q) (v : Fin M → V → ℝ),
    (∀ k, Measurable (π k)) ∧ (∀ k, Integrable (v k)) ∧ (∀ k, 0 ≤ᵐ[volume] v k) ∧
    ν = (∑ k, (volume.withDensity (fun z => ENNReal.ofReal (v k z))).map (π k)) ∧
    ∀ k, Tendsto (fun j => ∫ z, ‖weightedDensity hr W (Ω j) k z - v k z‖) atTop (𝓝 0)

theorem volume_on_joint_atlas (D : ∀ g n, DMClasses.{0} g n) (H : OnJointAtlas D)
    {Q : Type} [MeasurableSpace Q] (ν : Measure Q) (L : Fin n → ℝ)
    (h : ChartApproximation hr ν L) :
    ν univ ≠ ⊤ ∧ (ν univ).toReal =
      ∑ d ∈ WP.degreeTuples g n, geometricBracket (D g n) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ (d i) * (2 * d i + 1).factorial) := by
  obtain ⟨_, W, w, c, Ω, s, π, v, hp, hv, hn, hm, he⟩ := h
  obtain ⟨w', c', hD⟩ := H g n hr
  rw [hD, classesFromCusp_eq hr w' w c' c]
  exact local_volume_polynomial hr W ν w c L Ω s π v hp hv hn hm he

variable {P : WP.PsiTheory} (I : IntersectionRealization.{0} P)
    (H : OnJointAtlas I.classes)
    (M : ∀ _g n : ℕ, (Fin n → ℝ) → Type) [∀ g n L, MeasurableSpace (M g n L)]
    (μ : ∀ g n L, Measure (M g n L))
    (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n), (∀ i, 0 ≤ L i) →
      ChartApproximation hs (μ g n L) L)

def geometryOfCharts : WeilPeterssonGeometry.{0,0} P where
  toIntersectionRealization := I
  Moduli := M
  wpMeasure := μ
  finite_volume g n L hs hL :=
    (volume_on_joint_atlas hs _ H _ _ (h g n L hs hL)).1
  volume_polynomial g n L hs hL :=
    (volume_on_joint_atlas hs _ H _ _ (h g n L hs hL)).2

theorem geometryOfCharts_classes :
    (geometryOfCharts I H M μ h).toIntersectionRealization = I := rfl

theorem geometryOfCharts_volume (g n : ℕ) (L : Fin n → ℝ) :
    wpVolume (geometryOfCharts I H M μ h) g n L = (μ g n L univ).toReal := rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
