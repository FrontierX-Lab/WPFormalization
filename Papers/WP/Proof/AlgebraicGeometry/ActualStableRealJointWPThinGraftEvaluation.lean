import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftDisjoint

/-! Integrate the actual child masses against the one-dimensional twist density. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

namespace Graft

open Sweep Cutting WP.Analysis.DifferentialPolynomials
variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory

theorem compute {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) (hf : Continuous f)
    (m : ℝ → ℝ≥0∞) (hm : ∀ x ∈ Ioo 0 R, m x ≠ ⊤)
    (he : ∀ x ∈ Ioo 0 R, (m x).toReal = f x) :
    (∫⁻ x in Ioo 0 R, m x * ENNReal.ofReal x ∂Leading.ray).toReal =
      ∫ x in (0 : ℝ)..R, x * f x := by
  have ha : Leading.ray.restrict (Ioo 0 R) = volume.restrict (Ioo 0 R) :=
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self
  let q := fun x => ENNReal.ofReal (x * f x)
  have hq : Measurable q := (measurable_id.mul hf.measurable).ennreal_ofReal
  have h (x : ℝ) (hx : x ∈ Ioo 0 R) : m x * ENNReal.ofReal x = q x := by
    rw [mul_comm,show q x = _ from ENNReal.ofReal_mul hx.1.le,← he x hx,
      ENNReal.ofReal_toReal (hm x hx)]
  have heq : (∫⁻ x in Ioo 0 R, m x * ENNReal.ofReal x) = ∫⁻ x in Ioo 0 R, q x :=
    lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo h)
  have hq' : ∀ᵐ x ∂volume.restrict (Ioo 0 R), q x < ⊤ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  rw [ha,heq,← integral_toReal hq.aemeasurable hq',intervalIntegral.integral_of_le hR.le,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hp : 0 ≤ f x := (he x hx) ▸ ENNReal.toReal_nonneg
  exact ENNReal.toReal_ofReal (mul_nonneg hx.1.le hp)

def Evaluates (S : Fixed) (B : Tests S) (g : ℕ) (q : List (Fin n × ℝ)) :=
  ∀ (U : Profile S) (L : Fin n → ℝ), (∀ i ∈ q.map Prod.fst, L i = 0) →
    (List.ofFn U.L).Perm (padded L q.length) →
    (actual U.surface B).toReal = boxIntegral ((V) g n) q L

theorem terminal (hn : 0 < n) (S : Fixed) (hg : S.g = g) : Evaluates (n := n) S univ g [] := by
  intro U L _ hp
  have hl : (List.ofFn U.L).Perm (List.ofFn L) := by simpa [padded] using hp
  have hn : 0 < S.n := by
    have := hl.length_eq
    simp only [List.length_ofFn] at this
    omega
  subst g
  have hv : actual U.surface univ = U.surface.ν univ := rfl
  rw [hv,U.surface.measure_volume]
  exact (Numerical.volume topologicalPsiTheory hn S.hs U.L U.nonneg).trans (reindex hl)

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
