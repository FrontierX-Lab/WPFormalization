import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTrace

/-! Descent of the actual determinant norms under all comparison arrows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable {R : P.Pairs} {i j : Index Y} {x y : Model d}
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    (a : P.curve i x ⟶ P.curve j y)

theorem detTrace_sheets (R : P.Pairs) (u : Cutoff P) (k : DetFrames P)
    (hx : x ∈ (P i).coordinates.domain) :
    detMetricTrace R u i k x = ∑ᶠ t : P.Sheets i u.target x u.support,
      u.weight t.1.val * Complex.normSq (detScalar (P := P) t.2 k) := by
  unfold detMetricTrace trace
  symm
  apply finsum_eq_of_bijective (sheetEquiv R hx u.inside) (Equiv.bijective _)
  intro t
  rw [detContribution, detSheet hx k R u.inside]
  rfl

include hx hy in
theorem detTrace_equivariant (R : P.Pairs) (u : Cutoff P) (k : DetFrames P) :
    detMetricTrace R u i k x =
      Complex.normSq (detScalar a k) * detMetricTrace R u j k y := by
  rw [detTrace_sheets R u k hx, detTrace_sheets R u k hy, mul_finsum]
  symm
  apply finsum_eq_of_bijective (precompose a u) (Equiv.bijective _)
  intro t
  change _ = u.weight t.1.val * Complex.normSq (detScalar (P := P) (i := i)
    (j := u.target) (x := x) (y := t.1.val) (a ≫ t.2) k)
  rw [detScalar_comp, map_mul]
  ring

theorem detTrace_compatible (u : Cutoff P) (k : DetFrames P) (b : Arrow R)
    (hz : x ∈ (diagram R).overlap b) :
    detMetricTrace R u b.i k x = Complex.normSq ((detLine R k).changeFrame b x) *
      detMetricTrace R u b.j k ((diagram R).arrow b x) := by
  have hl := b.branch.left x hz
  have hr := b.branch.right x hz
  have h₁ := b.branch.source hz
  have h₂ := b.branch.target (b.branch.change.map_source hz)
  obtain ⟨e, he⟩ := exists_iso_of_point h₁ h₂ hl hr
  change _ = Complex.normSq (detFactor R k b.i b.j (b.branch.point x)) * _
  rw [detFactor_point h₁ h₂ e k he]
  exact detTrace_equivariant h₁ h₂ e R u k

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
