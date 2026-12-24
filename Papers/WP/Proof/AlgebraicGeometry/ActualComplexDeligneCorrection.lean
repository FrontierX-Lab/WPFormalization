import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneShiftPotential
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeCutoff

/-! Glue a change of regularization on a compact region of full partition weight. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

variable {w f h Ω r : ℂ → ℝ}

/-- A compact correction supported where the ratio being read is harmonic. -/
def Correction (w f h Ω r : ℂ → ℝ) : Prop :=
  ∃ c : ℂ → ℝ, Test c ∧ (∀ z ∈ tsupport w, r z - (Ω z - dd f z) = dd c z) ∧
    ∀ z, c z ≠ 0 → w =ᶠ[𝓝 z] 1 ∧ HarmonicAt h z

theorem dd_zero_at (z : ℂ) : dd 0 z = 0 := by
  rw [laplace (f := 0) contDiff_const]
  simp

theorem no_correction (he : ∀ z ∈ tsupport w, r z = Ω z - dd f z) :
    Correction w f h Ω r :=
  ⟨0,⟨contDiff_const,HasCompactSupport.zero⟩,
    fun z hz => by rw [he z hz,sub_self,dd_zero_at],fun _ hu => (hu rfl).elim⟩

theorem make_correction (hf : ContDiff ℝ ∞ f) {K U : Set ℂ}
    (hk : IsCompact K) (ho : IsOpen U) (hu : K ⊆ U)
    (he : ∀ z ∈ K, w =ᶠ[𝓝 z] 1 ∧ HarmonicAt h z)
    (ha : ∀ z ∈ tsupport w, z ∉ K → r z = Ω z - dd f z)
    {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hK : ∀ z ∈ K, r z = Ω z - dd g z)
    (hU : ∀ z ∈ U, z ∉ K → f z = g z) :
    Correction w f h Ω r := by
  obtain ⟨φ,hφ,hc,hs,h₁⟩ := Relative.compact_cutoff hk ho hu
  let c := φ * (f - g)
  have h₀ (z) (hz : z ∉ K) : c z = 0 := by
    by_cases hy : φ z = 0
    · rw [show c z = _ from Pi.mul_apply _ _ _,hy,zero_mul]
    have hy' : z ∈ U := hs (subset_closure (show z ∈ Function.support φ from hy))
    simp only [c,Pi.mul_apply,Pi.sub_apply,hU z hy' hz,sub_self,mul_zero]
  refine ⟨c,⟨hφ.mul (hf.sub hg),hc.mul_right⟩,?_,fun z hz =>
    he z (Classical.byContradiction fun hn => hz (h₀ _ hn))⟩
  intro z hz
  by_cases hy : z ∈ K
  · have hv : c =ᶠ[𝓝 z] f - g := by
      filter_upwards [h₁ z hy] with y hh
      simp only [c,Pi.mul_apply,show φ y = 1 from hh,one_mul]
    have hu' : dd c z = dd (f - g) z := Relative.congr Radial.J hv _ _
    rw [hu',sub hf hg,hK z hy]
    ring
  have hv : c =ᶠ[𝓝 z] 0 := by
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hy] with y hh
    exact h₀ y hh
  have hu' : dd c z = dd 0 z := Relative.congr Radial.J hv _ _
  rw [hu',dd_zero_at,ha z hz hy,sub_self]

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
