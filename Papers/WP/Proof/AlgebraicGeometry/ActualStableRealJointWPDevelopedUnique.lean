import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGermUnique

/-! Independence of the developing map for the deformation of an actual smooth curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface

open Physical.Liouville ComplexEtale.Pieces.Moving.FibreIntegral
open ComplexEtale.Pieces.Moving.FibreIntegral.Relative


variable {hr} {C}
variable {d : ℕ}

def Develops {ι : Type} [Fintype ι] {x : Model d} (χ : Cover ι (Hermitian.J d) x)
    (φ : ι → Model d × ℂ → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (φ i)) ∧ ∃ a : ι → Model d × ℂ → ℂ,
    (∀ i z, locus χ i z → Physical.Liouville.Charts (φ i) (a i) (x, z)) ∧
    ∀ i j z, z ∈ (χ.change i j).coord.source → Physical.Liouville.Overlap (χ.change i j).F (a i)
      (a j) (x, z)

variable (S : System (Drop.forget hr) C) {x : Model d} {χ : Cover (Fin S.size) (Hermitian.J d) x}
    (hk : ∀ i j, (χ.change i j).coord = (S.disk i).small.change (S.disk j).small)
    {φ ψ : Fin S.size → Model d × ℂ → ℝ}

include hk

theorem developed_unique (h : Develops χ φ) (h' : Develops χ ψ) (i : Fin S.size)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) : φ i =ᶠ[𝓝 (x, z)] ψ i := by
  obtain ⟨hf, a, ha, he⟩ := h
  obtain ⟨hg, b, hb, he'⟩ := h'
  exact metric_germ S hk (developed_ratio ha he hb he') hf hg
    (fun j t ht => hyperbolic_chart (hf j) (metric_of_chart (ha j t ht)))
    (fun j t ht => hyperbolic_chart (hg j) (metric_of_chart (hb j t ht))) i hz

theorem beltrami_unique (h : Develops χ φ) (h' : Develops χ ψ) (i : Fin S.size)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) (u : Model d) :
    deformation (Hermitian.J d) (φ i) u =ᶠ[𝓝 (x, z)] deformation (Hermitian.J d) (ψ i) u :=
  beltrami_germ (developed_unique S hk h h' i hz) _ _

theorem integrated_unique
    (hi : ∀ i z, (x, z) ∈ tsupport (χ.weight i i) → z ∈ ball (0 : ℂ) (S.disk i).small.r)
    (h : Develops χ φ) (h' : Develops χ ψ) : integrated χ φ = integrated χ ψ := by
  funext u v
  have ht : traceDensity χ φ u v = traceDensity χ ψ u v := by
    funext i z
    unfold traceDensity
    by_cases hw : χ.weight i i (x, z) = 0
    · simp only [hw, zero_mul]
    have H := beltrami_unique S hk h h' i (hi i z (subset_tsupport _ hw))
    rw [(H u).self_of_nhds, (H v).self_of_nhds]
  simp only [integrated, ht]

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
