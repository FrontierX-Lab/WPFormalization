import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeSeparate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeMerPull

/-! Comparison of regular sections with analytic functions on a smooth compact curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation


open IsManifold
variable {x : Surface hr C} {U : C.prestable.curve.Opens} {f g₁ : Surface hr C → ℂ}

local notation "poles" => outside hr U
local notation "H₁" => nativeStructureCohomology q 1

theorem mer_section (hr : 2 < 2 * g + n) (hu : (U : Set (X)).Nonempty)
    (b : Γ(X, U)) (x : Surface hr C) : Mer (readSection b) x := by
  refine mer_pull id contMDiff_id (fun y => ?_) hu b x
  simp

theorem ratio (hU : IsAffineOpen U) (hu : (U : Set (X)).Nonempty)
    (hm : ∀ y, Mer f y) (ho : ∀ y, site y ∈ U → Hol f y) :
    ∃ a b : Γ(X, U), b ≠ 0 ∧ ∀ y : M, site y ∈ U → readSection a y = readSection b y * f y := by
  classical
  let _ : Fintype (poles) := (exceptional hr hu).fintype
  let _ := (Deligne.Split.stable_fibre C).finiteH1
  let _ := actualOpenGroundAlgebra q U
  let N := Module.finrank ℂ ((poles) → H₁) + 1
  obtain ⟨b,hb⟩ := independent hr hU hu N
  let F (i : Fin N) : M → ℂ := readSection (b i) * f
  choose v hv using fun p : (poles) => obstruction p.val F
    (fun i => (mer_section hr hu (b i) p.val).mul (hm _))
  let V (i : Fin N) (p : poles) := v p i
  have hn : ¬ LinearIndependent ℂ V := by
    intro h
    have he := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at he
    exact Nat.not_succ_le_self _ he
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let B := ∑ i, c i • b i
  have hB : B ≠ 0 := fun h => hi (Fintype.linearIndependent_iff.mp hb c h i)
  have he : (∑ i, c i • F i) = readSection B * f := by
    rw [show readSection (hr := hr) B =
        ∑ i, c i • readSection (b i) from combination c b,Finset.sum_mul]
    simp only [F,smul_mul_assoc]
  have hs (p : poles) : ∃ s : Γ(X, away p.val),
      Extends (readSection B * f - readSection s) p.val := by
    rw [← he]
    apply hv p c
    have h := congrFun hc p
    rwa [Finset.sum_apply] at h
  obtain ⟨a,ha⟩ := assemble hu (f := readSection B * f)
    (fun y hy => (hol_section B hy).mul (ho y hy)) hs
  exact ⟨a,B,hB,ha⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
