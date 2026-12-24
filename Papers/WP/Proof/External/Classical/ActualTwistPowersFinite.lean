import Papers.WP.Proof.External.Classical.ActualFramedFiniteRoot

/-! Finite-dimensionality for every exponent of a line admitting a generated power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

open Filter
variable {P F G H : W.Modules} {d : ℕ}


variable [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]

theorem GeneratedPower.finite_all (g : GeneratedPower q M) (hm : HasUnitFrames M)
    (hd : topologicalKrullDim W ≤ ↑d) (n : ℕ) :
    Module.Finite K (globalSpace q ((powerStep (lineDual M) n).obj (unit W))) := by
  obtain ⟨k, hk, hg⟩ := g
  have hf := hm.dual.iterate (hasUnitFrames_unit W) n
  apply finite_of_positive_power hf hk
  have he := (frame_power_grid hm.dual hm.dual (hasUnitFrames_unit W) n 0 k).some
  rw [Nat.zero_mul, Nat.mul_comm n k] at he
  exact finite_isomorphic ((dual_multiple hm (hasUnitFrames_unit W) k n).some ≪≫ he.symm)
    (finite_twist_ambient hg hd n)

omit [CharZero K] [IsAlgClosed K] [Uncountable K] in
theorem grid_contract (hl : HasUnitFrames L) (hm : HasUnitFrames M) (hf : HasUnitFrames F)
    {s m : ℕ} (h : HasGeneratedCharts q (ray L M m s)) :
    ModuleEmbedding ((grid L M (s * m) s).obj F) F := by
  let _ := proper_noetherian q
  have hc : HasSectionCover ((grid L M (s * m) s).obj (unit W)) := by
    unfold ray pencilInverseLine at h
    rw [Nat.mul_one] at h
    exact h.cover
  obtain ⟨u, hu⟩ := hc.generated (genericPoint ↥W)
  have e := (frame_grid hl hm hf (s * m) s).some.symm ≪≫ (frame_comm hc.frames hf).some
  have hmono := inverse_section_mono hc.frames u hu.ne_zero
  exact (ModuleEmbedding.ofIso e).trans
    ((power_embedding hf ⟨u, hmono⟩ 1).trans (.ofIso (frame_unit hf).some.symm))

end Bivariate
end WP.NefFoundations
