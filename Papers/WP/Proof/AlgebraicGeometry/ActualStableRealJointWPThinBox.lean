import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinCriterion

/-! Integrate the physical length and twist density over a finite rectangle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory

abbrev labelMass (g n : ℕ) (L : Fin n → ℝ) := (actualWPModuliMeasure g n L univ).toReal

def boxIntegral (f : (Fin n → ℝ) → ℝ) : List (Fin n × ℝ) → (Fin n → ℝ) → ℝ
  | [], L => f L
  | (i,r) :: q, L => ∫ x in (0 : ℝ)..r, x * boxIntegral f q (Function.update L i x)

def radii (q : List (Fin n × ℝ)) := ∀ p ∈ q, 0 < p.2

theorem box_congr {f u : (Fin n → ℝ) → ℝ}
    (h : ∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) → f L = u L)
    (q : List (Fin n × ℝ)) (hq : radii q) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    boxIntegral f q L = boxIntegral u q L := by
  induction q generalizing L with
  | nil => exact h L hL
  | cons a q ih =>
    obtain ⟨i,r⟩ := a
    have hr : 0 < r := hq _ (.head _)
    rw [boxIntegral,boxIntegral]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr.le]
    intro x hx
    exact congrArg (x * ·) (ih (fun p hp => hq _ (.tail _ hp)) _ (update_nonneg hL i hx.1))

theorem box_actual {g n : ℕ} (hg : 3 ≤ g) (hn : 0 < n) (q : List (Fin n × ℝ))
    (hq : radii q) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    boxIntegral (labelMass g n) q L = boxIntegral ((V) g n) q L :=
  box_congr (Numerical.volume (g := g) _ hn (by unfold Stable; omega)) q hq L hL

theorem cont_update (i : Fin n) :
    Continuous (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2) := by
  apply continuous_pi
  intro j
  by_cases he : j = i
  · simp only [he,Function.update_self]
    exact continuous_snd
  simp only [Function.update_of_ne he]
  exact (continuous_apply _).comp continuous_fst

theorem box_cont {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) (q : List (Fin n × ℝ)) :
    Continuous (boxIntegral f q) := by
  induction q with
  | nil => exact hf
  | cons a q ih =>
    obtain ⟨i,r⟩ := a
    have h := continuous_snd.mul (ih.comp (cont_update i))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun L x => x * boxIntegral f q (Function.update L i x)) h 0 r

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
