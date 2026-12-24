import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSheetSeam

/-! The positive foldings at the two branch values multiply to the annular deck transformation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

open Sphere
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "D₀" => Deck (Subtype.val R₀)
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
variable (ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
local notation "Γ" => linearGroup (BorderedWP.markedImage ρ)
local notation "π₀" => OrbitSurface.projection Γ
local notation "op" => oldPoint (Γ) ∘ π₀
local notation "X" => CompleteSurface (BorderedWP.markedImage ρ)


local notation "i₀" => (Complex.ofReal (Real.pi / 2) * Complex.I)
local notation "m" => BorderedWP.markedImage ρ
local notation "G" z:max i:max => z * PeripheralSystem.generator P i * z⁻¹

theorem sheet_product {R : ℝ} (hr : 0 < R) (i j : Fin n) {Φ : ℂ → X}
    (hp : Conformal (m) Φ 1) (hn : Conformal (m) Φ (-1))
    (hi : Φ 1 = markedCentre ρ i) (hj : Φ (-1) = markedCentre ρ j)
    (H : ℂ → ℍ) (hc : ContinuousOn H (halfSheet R))
    (hs : ∀ z ∈ halfSheet R, Φ (Complex.cosh z) = (op) (H z)) :
    ∃ a b : D₀, ∀ z ∈ halfSheet R,
      H (z + tw) = ρ.val.hom ((G b j) * (G a i)) • H z := by
  let f := fun z : ℂ => Φ (1 * z + 1)
  let g := fun z : ℂ => Φ (-1 * z + -1)
  have hf : Conformal (m) f 0 :=
    conformal_affine (w := 0) (b := 1) one_ne_zero (by simpa using hp)
  have hg : Conformal (m) g 0 :=
    conformal_affine (w := 0) (b := -1) (neg_ne_zero.mpr one_ne_zero) (by simpa using hn)
  obtain ⟨a,ha⟩ := sheet_seam h ρ hr i hf (by simpa [f] using hi) H hc
    (fun z hz => by simpa [f] using hs z hz)
  have ht : MapsTo (fun z => z + πi) (halfSheet R) (halfSheet R) := by
    intro z hz
    have hu : (z + πi).re = z.re := by simp
    exact ⟨by rw [hu];exact hz.1,by rw [hu];exact hz.2.1,by
      rw [Complex.cosh_add_pi_mul_I,Ne,neg_eq_iff_eq_neg];exact hz.2.2.2,by
      rw [Complex.cosh_add_pi_mul_I,Ne,neg_inj];exact hz.2.2.1⟩
  let K := fun z => H (z + πi)
  have hk : ContinuousOn K (halfSheet R) := hc.comp (by fun_prop) ht
  have hs' (z : ℂ) (hz : z ∈ halfSheet R) : g (Complex.cosh z - 1) = (op) (K z) := by
    rw [show K z = H (z + πi) from rfl,← hs _ (ht hz),Complex.cosh_add_pi_mul_I]
    exact congrArg Φ (by ring : -1 * (Complex.cosh z - 1) + -1 = -Complex.cosh z)
  obtain ⟨b,hb⟩ := sheet_seam h ρ hr j hg (by simpa [g] using hj) K hk hs'
  let d := lift ρ ((G b j) * (G a i))
  have h₁ : ContinuousOn (fun z => H (z + tw)) (halfSheet R) :=
    hc.comp (by fun_prop) (fun _ hz => strip_shift hz)
  have h₂ := (isometry_smul ℍ d.val).continuous.comp_continuousOn hc
  have h₃ : (-(i₀)) ∈ halfSheet R := by
    have h₀ : (i₀) ∈ halfSheet R :=
      strip_edge hr ⟨by positivity,by linarith [Real.pi_pos]⟩
    exact ⟨by simp,by simpa using hr,by rw [Complex.cosh_neg];exact h₀.2.2.1,
      by rw [Complex.cosh_neg];exact h₀.2.2.2⟩
  have h₄ : H (-(i₀) + tw) = d.val • H (-(i₀)) := by
    dsimp only [K] at hb
    rw [show -(i₀) + πi = i₀ by push_cast;ring] at hb
    unfold d
    rw [lift_smul,map_mul,mul_smul,← ha,← hb]
    congr 1
    push_cast
    ring
  have h₅ (z : ℂ) (hz : z ∈ halfSheet R) : π₀ (H (z + tw)) = π₀ (d.val • H z) := by
    refine Eq.trans ?_ (OrbitSurface.projection_smul (Γ) d _).symm
    apply (oldPoint_isOpenEmbedding (Γ)).injective
    have h' := hs _ (strip_shift hz)
    rw [Complex.cosh_periodic] at h'
    exact h'.symm.trans (hs z hz)
  refine ⟨a,b,fun z hz => ?_⟩
  rw [← lift_smul]
  exact (OrbitSurface.projection_isCoveringMap (Γ)).eqOn_of_comp_eqOn
    (half_sheet_connected hr) h₁ h₂ (fun _ hz => h₅ _ hz) h₃ h₄ hz


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
