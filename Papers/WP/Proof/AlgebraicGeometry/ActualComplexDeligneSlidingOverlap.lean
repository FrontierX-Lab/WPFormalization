import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreTestFunctions
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneAssignedFormula
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDisplayOverlap

/-! Compare the moving energies using different atlas sizes on the left, right and common fibre. -/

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

namespace Normalized

variable {g n k l : ℕ} {F G : StableMarkedCurveFamily ground g n}
    {x : Triple F} {y : Triple G}
    {c w : ℂ} {a : F ≅ G} {P : Resolved x k l c} {Q : Resolved y k l w}

open FibreIntegral Plane
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    {A : Plane.Cover ι} {B : Plane.Cover κ} {C : Plane.Cover μ}
    {Ω : ι → ℂ → ℝ} {Φ : κ → ℂ → ℝ} {Γ : μ → ℂ → ℝ}
    {s t r : A.functions} {s' t' r' : B.functions} {u v z : C.functions}

theorem Comparison.sliding (b : Comparison P Q a)
    (hΩ : ∀ i, Continuous (Ω i)) (hΦ : ∀ i, Continuous (Φ i)) (hΓ : ∀ i, Continuous (Γ i))
    (hA : ∀ i z, 0 ≤ A.weight i i z) (hB : ∀ i z, 0 ≤ B.weight i i z)
    (hC : ∀ i z, 0 ≤ C.weight i i z)
    (f : SlidingFormula A.tests Ω b.first b.common b.transported.cubic b.transported.quad t r s)
    (g : SlidingFormula B.tests Φ b.second b.common Q.norm.data.cubic Q.norm.data.quad t' r' s')
    (e : SlidingFormula C.tests Γ b.transported Q.norm.data b.h.D b.h.E u v z)
    (hl : (A.tests.energy hΩ).height s r = (C.tests.energy hΓ).height u z)
    (hr : (B.tests.energy hΦ).height s' r' = (C.tests.energy hΓ).height v z) :
    Overlap P.norm.data Q.norm.data a (A.tests.energy hΩ |>.height t s)
      (B.tests.energy hΦ |>.height t' s') := by
  have hc : Good b.common.cubic := b.commonD.symm ▸ b.h.goodD
  have hq : Good b.common.quad := b.commonE.symm ▸ b.h.goodE
  have hu : b.transported.Allowed b.common.cubic b.common.quad := by
    rw [b.commonD,b.commonE]
    exact b.h.src
  have hv : Q.norm.data.Allowed b.common.cubic b.common.quad := by
    rw [b.commonD,b.commonE]
    exact b.h.tgt
  rw [Energy.symmetry _ t s,Energy.symmetry _ t' s',
    ← height_eq _ b.allowed₁ b.one₁,← height_eq _ b.allowed₂ b.one₂,
    Energy.auxiliary (f.localize hΩ hA) b.allowed₁ hu b.good₁.1 b.good₁.2 hc hq,
    Energy.auxiliary (g.localize hΦ hB) b.allowed₂ hv b.good₂.1 b.good₂.2 hc hq]
  simp only [Energy.potential,hl,hr,b.commonD,b.commonE]
  exact Overlap.common _ b.h _ _ _ (e.localize hΓ hC)

end Normalized

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
