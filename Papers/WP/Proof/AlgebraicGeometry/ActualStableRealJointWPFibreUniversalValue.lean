import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreUniversalTransition

/-! The first cotangent jet relative to the sphere coordinate transforms by the genuine factor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface


open IsManifold
namespace Sphere.Universal

variable {qₙ : ℕ}

local notation "h₄" => (stable_count qₙ)
local notation "h₅" => (stable_count (qₙ + 1))
local notation "C₅" => StableMarkedCurveFamily K₀ 0 (qₙ + 4)
variable (C : StableMarkedCurveFamily K₀ 0 (qₙ + 4)) [Smooth C.prestable.projection]
    (A : AtMark C) (x : Retained.Chart C 0) (r : unit K₀ ≅ markedCotangent C 0)
local notation "L" => loc h₅ C false
local notation "p" => parametrization h₅ (C := C) A.D
local notation "k" => coordinate h₅ (C := C) A.D

open Scheme.IdealSheafData

variable (D : StableMarkedCurveFamily K₀ 0 (qₙ + 4)) [Smooth D.prestable.projection]
    (B : AtMark D) (y : Retained.Chart D 0) (s : unit K₀ ≅ markedCotangent D 0)
    {h l} (a : actualStableSelectedMarks (three (stable_count (qₙ + 1))) C h ⟶
      actualStableSelectedMarks (three (stable_count (qₙ + 1))) D l)

local notation "e₃" => asIso a
local notation "f₃" => Iso.hom (MarkedFamilyIso.iso (Iso.inv (e₃)))
local notation "u₀" => sectionAt C 0
local notation "v₀" => sectionAt D 0

local notation "L'" => loc h₅ D false
local notation "h₃" => AtMark.frameFactor (e₃) r s


theorem value_nested (i : y.U.val ≤ (f₃) ⁻¹ᵁ x.U.val) :
    normalizedValue C A x r = (h₃) * normalizedValue D B y s := by
  obtain ⟨u, hu⟩ := univ_parameter C x D y a i
  have h := (test_path C A x D B y a i u hu).deriv_eq
  have hd := (A.D.analytic_readOn x.t (mem_closedBall_self A.D.pos.le)
    (A.inside x)).differentiableAt
  have ht := (B.D.analytic_readOn y.t (mem_closedBall_self B.D.pos.le)
    (B.inside y)).differentiableAt
  have hv := (B.D.analytic_readOn u.val (mem_closedBall_self B.D.pos.le)
    (B.inside y)).differentiableAt
  have hd' : DifferentiableAt ℂ (A.D.readOn x.t) (normalizedPath C A 0) := by
    rw [path_zero]
    exact hd
  have ht' : DifferentiableAt ℂ (fun v => B.D.readOn y.t v * B.D.readOn u.val v)
      (normalizedPath D B 0) := by
    rw [path_zero]
    exact ht.mul hv
  rw [deriv_comp 0 hd' (path_analytic C A).differentiableAt,
    deriv_comp 0 ht' (path_analytic D B).differentiableAt, path_zero, path_zero,
    deriv_fun_mul ht hv, (B.parameter y).1, zero_mul, add_zero, B.scale y u] at h
  have hp := factor_universal C x r D y s a i u hu
  unfold normalizedValue AtMark.frameValue
  calc
    _ = (x.psiUnit r : ℂ) *
        (deriv (A.D.readOn x.t) 0 * deriv (normalizedPath C A) 0) := by ring
    _ = ((x.psiUnit r : ℂ) * (y.image u : ℂ)) *
        (deriv (B.D.readOn y.t) 0 * deriv (normalizedPath D B) 0) := by rw [h]; ring
    _ = _ := by rw [hp]; ring

theorem value_change :
    normalizedValue C A x r = (h₃) * normalizedValue D B y s := by
  have ht : (v₀) ⁻¹ᵁ ((f₃) ⁻¹ᵁ x.U.val ⊓ y.U.val) = ⊤ := by
    apply top_unique
    intro z _
    constructor
    · have he : (v₀) ≫ (f₃) = (u₀) := (e₃).inv.marks 0
      change ((v₀) ≫ (f₃)) z ∈ x.U.val
      rw [he]
      exact x.contains.ge (show z ∈ (⊤ : (K₀).Opens) from trivial)
    exact y.contains.ge (show z ∈ (⊤ : (K₀).Opens) from trivial)
  obtain ⟨w, hw⟩ := Retained.Chart.inside D 0 _ ht
  let j := 𝟙 (actualStableSelectedMarks (three (stable_count (qₙ + 1))) D l)
  have hj : (asIso j).inv = j := by simp [j]
  have hy' : w.U.val ≤ y.U.val := hw.trans inf_le_right
  have hy := value_nested D B y s D B w s j (by rw [hj]; exact hy')
  have hh := value_nested D B w s D B w s j (by rw [hj]; exact le_refl w.U.val)
  rw [hy, ← hh]
  exact value_nested C A x r D B w s a (hw.trans inf_le_left)

theorem normalizedScale_change (D : StableMarkedCurveFamily K₀ 0 (qₙ + 4)) [Smooth
  D.prestable.projection] {h l}
    (a : actualStableSelectedMarks (three (stable_count (qₙ + 1))) C h ⟶
      actualStableSelectedMarks (three (stable_count (qₙ + 1))) D l)
    (r : unit K₀ ≅ markedCotangent C 0) (s : unit K₀ ≅ markedCotangent D 0) :
    normalizedScale D s = AtMark.frameFactor (asIso a) r s * normalizedScale C r := by
  let B := atMarkDisc h₄ D
  let y := (chart_exists D 0).some
  let A := atMarkDisc h₄ C
  let x := (chart_exists C 0).some
  have hv := value_change C A x r D B y s a
  have hn : normalizedValue C A x r ≠ 0 :=
    mul_ne_zero (path_derivative C _) (A.frame_nonzero x r)
  have hm : normalizedValue D B y s ≠ 0 :=
    mul_ne_zero (path_derivative D _) (B.frame_nonzero y s)
  change (normalizedValue D B y s)⁻¹ = _ * (normalizedValue C A x r)⁻¹
  have hf := left_ne_zero_of_mul (hv.symm.trans_ne hn)
  rw [hv]
  field_simp

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
