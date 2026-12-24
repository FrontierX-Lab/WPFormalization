import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLaurentClearing

/-! Every functional on first cohomology of a quasicoherent module
on a finite line cover has an actual Laurent residue representative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace LaurentPolynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K) (M : X.Modules)

private abbrev P := Polynomial K
private abbrev L := LaurentPolynomial K
private abbrev U (i : Bool) := f ⁻¹ᵁ (linePolynomialChart K i).opensRange
private abbrev V := f ⁻¹ᵁ (lineOverlap K).opensRange
private abbrev C (i : Bool) := Γ(M, U f i)
private abbrev D := Γ(M, V f)
private abbrev hV (i : Bool) : V f ≤ U f i := f.preimage_mono (by
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right)
private abbrev chartP (i : Bool) : Module (P (K := K)) (C f M i) :=
  Module.compHom _ (actualLineChartCoefficient f i)
private abbrev chartK (i : Bool) : Module K (C f M i) :=
  Module.compHom _ ((actualLineChartCoefficient f i).comp Polynomial.C)
private abbrev overlapL : Module (L (K := K)) (D f M) :=
  Module.compHom _ (actualLineOverlapCoefficient f)
private abbrev overlapK : Module K (D f M) :=
  Module.compHom _ ((actualLineOverlapCoefficient f).comp LaurentPolynomial.C)
private abbrev res (i : Bool) := openModuleRestriction M (hV f i)

local instance base₀ : Module K (C f M false) := chartK f M false
local instance base₁ : Module K (C f M true) := chartK f M true

private abbrev δ := actualFiniteProjectiveLine_framedModuleGroundDifference f M


private theorem into_difference (i : Bool) :
    letI := overlapK f M
    Set.range (res f M i) ⊆ (δ f M).range := by
  let := overlapK f M
  rintro _ ⟨x,rfl⟩
  cases i
  · refine ⟨(-x,0), ?_⟩
    change -(res f M false (-x)) + res f M true 0 = res f M false x
    rw [map_neg, neg_neg, map_zero, add_zero]
  · refine ⟨(0,x), ?_⟩
    change -(res f M false 0) + res f M true x = res f M true x
    rw [map_zero, neg_zero, zero_add]

variable [IsFinite f] [M.IsQuasicoherent]

private theorem finite_support (v : letI := overlapK f M; Module.Dual K (D f M))
    (hv : ∀ z, v (δ f M z) = 0) (x : D f M) :
    letI := overlapL f M
    (Function.support (fun k : ℤ => v ((T (-1 - k) : LaurentPolynomial K) • x))).Finite := by
  let := overlapK f M
  let := overlapL f M
  obtain ⟨a,ha⟩ := clears f M true x
  obtain ⟨b,hb⟩ := clears f M false x
  apply (Set.finite_Icc (-(a : ℤ) - 1) (b : ℤ)).subset
  intro k hk
  by_contra hn
  have hz : (T (-1 - k) : LaurentPolynomial K) • x ∈ (δ f M).range := by
    rcases not_and_or.mp hn with h|h
    · apply into_difference f M true
      have he : -1 - k = (((-1 - k).toNat : ℕ) : ℤ) := by omega
      rw [he]
      exact ha _ (by omega)
    · apply into_difference f M false
      have he : -1 - k = -(((1 + k).toNat : ℕ) : ℤ) := by omega
      rw [he]
      exact hb _ (by omega)
  obtain ⟨z,hz⟩ := hz
  exact hk ((congrArg v hz.symm).trans (hv z))

set_option maxHeartbeats 1300000 in
-- Work directly on the genuine quotient. No bases of the module are used.
theorem residue_vanishing (h : Subsingleton (actualFiniteProjectiveLine_residueDual f M)) :
    Subsingleton (actualNativeAffineModuleCohomology (f ≫ lineStructureMorphism K) M 1) := by
  let := overlapK f M
  let := overlapL f M
  let : IsScalarTower K (LaurentPolynomial K) (D f M) := IsScalarTower.of_compHom K _ _
  let e := actualFiniteProjectiveLine_framedModuleGroundDifferenceEquivNativeH1 f M
  refine ⟨fun a b => sub_eq_zero.mp ?_⟩
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro v
  let p := (δ f M).range.mkQ
  let w := v.comp (e.toLinearMap.comp p)
  have hw (z) : w (δ f M z) = 0 := by
    have hp : p (δ f M z) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨z, rfl⟩
    change v (e (p (δ f M z))) = 0
    rw [hp, map_zero, map_zero]
  obtain ⟨l,hl⟩ := represents w (finite_support f M w hw)
  have hl' : l ∈ actualFiniteProjectiveLine_residueDual f M := fun z => (hl _).trans (hw z)
  have hzero : l = 0 := congrArg Subtype.val (h.elim ⟨l,hl'⟩ 0)
  obtain ⟨y,hy⟩ := e.surjective (a - b)
  obtain ⟨z,hz⟩ := (δ f M).range.mkQ_surjective y
  rw [← hy, ← hz]
  change w z = 0
  rw [← hl, hzero]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
