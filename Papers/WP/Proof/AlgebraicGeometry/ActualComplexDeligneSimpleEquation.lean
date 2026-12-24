import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDiskDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePointDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalWholeAffineMarkLine

/-! Simple vanishing of the actual frame coefficient of a split
equation. This also applies after rescaling the value maps of a cut. -/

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

attribute [local instance] Split.Divisor.finite Split.Divisor.reduced
  Split.Divisor.closed Split.Divisor.lft

variable (B : Split.Divisor F d) (y : B.Z)
    {j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}
local notation "pt" => Split.point q B.f y
local notation "res" => openCoefficientRestriction

variable (T : Forget.Fibre.Disk F.prestable.projection)

theorem geometric_place (i : Fin B.count) :
    ∃ A : Place B.toCut i, A.point = Split.point q B.f (B.index i) := by
  refine ⟨⟨Split.point q B.f (B.index i),Split.point_ground q B.f _,?_⟩,rfl⟩
  intro e _ s hs
  rw [Split.point_value] at hs
  exact (Split.nonzero q O U B.f (frame).covers (Split.unit F) (B.index i) s).mpr hs

theorem simple_section (hp : T.point 0 = pt) (hj : B.f y ∈ dom j) :
    T.readOn (B.sectionValue.val j) 0 = 0 ∧
    deriv (T.readOn (B.sectionValue.val j)) 0 ≠ 0 := by
  let _ : IsProper q := F.prestable.proper
  let _ : IsClosedImmersion (pt) := isClosedImmersion_of_comp_eq_id q (pt)
    (Split.point_ground q B.f y)
  obtain ⟨V,hV,hz,_,hv,_,hk⟩ := parameter B y hj
  have ht : (pt) ⁻¹ᵁ V = ⊤ := by
    apply top_unique
    intro a _
    change (pt) a ∈ V
    rw [Split.point_value]
    exact hz
  have he : (pt).ker.ideal ⟨V,hV⟩ = RingHom.ker (actualMarkedOpenEvaluation (pt) V ht.ge) :=
    actualMarkedOpenEvaluation_kernel (pt) ⟨V,hV⟩ ht
  rw [Scheme.Hom.ker_apply] at he
  have hl : ⊤ ≤ T.point 0 ⁻¹ᵁ V := hp.symm ▸ ht.ge
  have hL : actualMarkedOpenEvaluation (T.point 0) V hl =
      actualMarkedOpenEvaluation (pt) V ht.ge := by simp only [hp]
  let _ : IsAffine V := hV
  obtain ⟨h₀,h₁⟩ := simple T hl _ (show RingHom.ker (actualMarkedOpenEvaluation
    (T.point 0) V hl) = Ideal.span {res hv (B.sectionValue.val j)} by
      rw [hL]; exact he.symm.trans hk)
  have hr := restrict_read T hv hl (B.sectionValue.val j)
  rw [← hr.eq_of_nhds,← hr.deriv_eq]
  exact ⟨h₀,h₁⟩

theorem simple_coeff (hp : T.point 0 = pt) (hj : B.f y ∈ dom j) (hD : D.eqn = B.toCut.eqn) :
    coeff T j D 0 = 0 ∧ deriv (coeff T j D) 0 ≠ 0 := by
  have he : (section_exists D).choose = B.sectionValue :=
    DirectSum.of_injective d ((section_exists D).choose_spec.trans hD)
  rw [coeff,he]
  exact simple_section B y T hp hj

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
