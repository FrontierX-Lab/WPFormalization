import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneProjectOrbits
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageAvoid

/-! Fibrewise logarithmic flatness is independent of the representative of a marked curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

open SmoothingDensity

namespace Projection

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (i : Index Z)
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "p₀" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family (F.onIndex i))))

open Fibre

open Pieces.Moving.FibreIntegral.Relative LogCorrection

variable (R : P.Pairs) {S : Q.Pairs}
    {j : Index Z} {x y : Model e}

include R in
theorem flat_transfer [∀ t, LocallyOfFiniteType (Z t).ground]
    (m : Hermitian.Metric (line S 0))
    (hx : x ∈ (Q i).coordinates.domain) (hy : y ∈ (Q j).coordinates.domain)
    (b : Q.curve i x ⟶ Q.curve j y)
    (h : F.FibreFlat m j y) : F.FibreFlat m i x := by
  obtain ⟨a,rfl,rfl,ha,rfl⟩ := (overlap_iff S hx hy).mp ⟨b⟩
  let f := a.branch.change
  intro z u hu he hv
  subst x
  let v := fun w => factor S a.i a.j 0 (a.branch.point (u w))
  have hv' : AnalyticAt ℂ v z :=
    ((show RegularNear _ (u z) from a.branch.regular _ ha).self_of_nhds
      (Pieces.coeff S a.i a.j 0).val).comp hu
  have ht := hu.continuousAt.eventually (f.open_source.eventually_mem ha)
  have H (w) (hw : u w ∈ f.source) :
      Nonempty (P.curve (F.onIndex a.i) (F.onChart a.i (u w)) ⟶
        P.curve (F.onIndex a.j) (F.onChart a.j (f (u w)))) := by
    apply (P.orbit_eq (F.projectObject ⟨a.i,u w,a.branch.source hw⟩)
      (F.projectObject ⟨a.j,f (u w),a.branch.target (f.map_source hw)⟩)).mp
    apply F.projectObject_invariant R S
    exact (overlap_iff S (a.branch.source hw) (a.branch.target (f.map_source hw))).mpr
      ⟨a,rfl,rfl,hw,rfl⟩
  have hl := h z (f ∘ u) ((a.branch.analytic _ ha).comp hu) rfl (by
    filter_upwards [hv,ht] with w hw ht'
    exact ⟨(H w ht').some.symm ≫ hw.some ≫ (H z ha).some⟩)
  apply hl.with_unit hv' (factor_nonzero S a.i a.j 0 _)
  filter_upwards [ht] with w hw
  have he' := log_change m (a.branch.source hw) (a.branch.target (f.map_source hw))
    (a.branch.left _ hw) (a.branch.right _ hw)
  exact (sub_add_cancel _ _).symm.trans (congrArg (· + _) he'.symm)

end Projection
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
