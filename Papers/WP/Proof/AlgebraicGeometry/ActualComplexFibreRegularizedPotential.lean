import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDiskIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreHarmonicPotential

/-! The signed sum of truncated potentials of the zeroes and poles
has precisely the prescribed regularized divisor curvature. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Plane

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
open _root_.AlgebraicGeometry CategoryTheory

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {ι : Type} [Fintype ι] {C : Cover ι}
    {g n k l a b : ℕ} {F : StableMarkedCurveFamily ground g n}
    {x : Triple F} {p q : Data x k l} {D : Cut F a b}

private theorem dd_add {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (z : ℂ) : dd (f + g) z = dd f z + dd g z := by
  unfold dd hessian
  rw [dir_add hf hg, dir_add hf hg,
    dir_add (smooth_dir hf _) (smooth_dir hg _),
    dir_add (smooth_dir hf _) (smooth_dir hg _)]
  simp only [Pi.add_apply]
  ring

private theorem dd_zero (z : ℂ) : dd 0 z = 0 := by
  rw [laplace (f := 0) contDiff_const]
  simp

private theorem smooth_sum {f : Fin b → ℂ → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (s : Finset (Fin b)) : ContDiff ℝ ∞ (∑ j ∈ s, f j) := by
  rw [show (∑ j ∈ s, f j) = fun z => ∑ j ∈ s, f j z from funext (fun _ =>
    Finset.sum_apply _ _ _)]
  exact ContDiff.sum fun j _ => hf j

private theorem dd_sum {f : Fin b → ℂ → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (s : Finset (Fin b)) (z : ℂ) : dd (∑ j ∈ s, f j) z = ∑ j ∈ s, dd (f j) z := by
  induction s using Finset.induction_on with
  | empty => simp [dd_zero]
  | @insert i s hi ih =>
      have hh := smooth_sum hf s
      rw [Finset.sum_insert hi, Finset.sum_insert hi, dd_add (hf i) hh, ih]

namespace Centers

variable {L : Disks p q D (ι × ℂ)} (B : Centers C L)

open Classical in
def term (i : ι) (j : Fin b) (z : ℂ) : ℝ :=
  if i = B.label j then Radial.trunc (L.piece j).radius (‖z‖ ^ 2) else 0

def potential (i : ι) := ∑ j, B.term i j

theorem smooth_term (i : ι) (j : Fin b) : ContDiff ℝ ∞ (B.term i j) := by
  unfold term
  by_cases h : i = B.label j
  · simp only [h, ↓reduceIte]
    exact (Radial.trunc_smooth (L.piece j).positive).comp (contDiff_norm_sq ℂ)
  · simp only [h, ↓reduceIte]
    exact contDiff_const

theorem smooth (i : ι) : ContDiff ℝ ∞ (B.potential i) :=
  smooth_sum (B.smooth_term i) _

theorem dd_term (i : ι) (j : Fin b) (z : ℂ) :
    dd (B.term i j) z = -B.part j i z := by
  unfold term part
  by_cases h : i = B.label j
  · simp only [h, ↓reduceIte, Radial.zeroForm, Radial.localForm,
      ContinuousAlternatingMap.neg_apply, neg_neg, dd]
    have he := B.smooth_term i j
    unfold term at he
    simp only [h, ↓reduceIte] at he
    exact (dc_two Radial.J he.contDiffAt _ _).symm
  · simp only [h, ↓reduceIte, neg_zero]
    exact dd_zero z

theorem curvature (i : ι) (z : ℂ) :
    dd (B.potential i) z = -B.density i z := by
  rw [potential, dd_sum (B.smooth_term i), density]
  simp only [dd_term, Finset.sum_neg_distrib]

end Centers

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
