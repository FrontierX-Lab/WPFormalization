import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEvaluationPoint

/-! Comparison with the actual evaluations on each homogeneous piece.
The two scales may depend on the degree and the local frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

open ArbitraryLogarithmic WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections TopologicalSpace

namespace Evaluation

variable {g n k l u v d e : ℕ} {F : StableMarkedCurveFamily ground g n}
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve
local notation "O" => Split.opens F
local notation "U" => Split.units F
local notation "E" => actualAffineSectionRing_gradeInclusion q O U
local notation "p₀" => IsLocalRing.closedPoint ℂ
local notation "frame" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "dom" => Split.W O
variable {D : Cut F d u}

private theorem proportional {R : Type} [CommRing R] [Algebra ℂ R]
    (P : Submodule ℂ R) (f b : R →ₐ[ℂ] ℂ) (hf : ∃ y ∈ P, f y ≠ 0)
    (hb : ∀ y ∈ P, f y ≠ 0 → b y ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ P, f x = c * b x := by
  obtain ⟨y,hy,hn⟩ := hf
  have hm := hb y hy hn
  refine ⟨f y / b y,div_ne_zero hn hm,?_⟩
  intro x hx
  have he : f ((b y) • x - (b x) • y) = 0 := by
    by_contra h
    apply hb _ (P.sub_mem (P.smul_mem _ hx) (P.smul_mem _ hy)) h
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero] at he
  rw [div_mul_eq_mul_div,eq_div_iff hm,mul_comm,he,mul_comm]

variable {i : Fin u} (A : Place D i)
    {j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}

theorem Place.scale (h : ⊤ ≤ A.point ⁻¹ᵁ dom j) (hr : 2 < 2 * g + n) (he : 2 ≤ e) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ actualStablePowerPiece F e, A.read h x = c * D.eval i x := by
  refine proportional _ _ _ ?_ (fun x hx => A.nonzero h (by omega) hx)
  obtain ⟨s,hs⟩ := Split.power_generated F hr he (A.point p₀)
  refine ⟨E e s,⟨s,rfl⟩,?_⟩
  rw [Place.read,Split.eval_of,actualLinePowerRationalFrameEvaluation_ne_zero_iff _ _ _ _
    (Split.unit F)]
  exact hs

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
