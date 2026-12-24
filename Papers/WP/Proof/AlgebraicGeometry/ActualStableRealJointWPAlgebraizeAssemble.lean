import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeConstant
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeObstruction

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

abbrev outside (hr : 2 < 2 * g + n) (U : C.prestable.curve.Opens) :=
  {x : Surface hr C | site x ∉ U}

local notation "poles" => outside hr U
local notation "H₁" => nativeStructureCohomology q 1

theorem assemble (hU : (U : Set (X)).Nonempty)
    (ho : ∀ y, site y ∈ U → Hol f y)
    (hs : ∀ p : poles, ∃ s : Γ(X, away p.val), Extends (f - readSection s) p.val) :
    ∃ a : Γ(X, U), ∀ y : M, site y ∈ U → readSection a y = f y := by
  classical
  have hS : (poles).Finite := exceptional hr hU
  let _ : Fintype (poles) := hS.fintype
  choose s h using hs
  let F (p : poles) : M → ℂ := readSection (s p)
  have hu (p : poles) : U ≤ away p.val := by
    intro y hy he
    exact p.property ((show y = site p.val from he) ▸ hy)
  have hf : ∀ y ∉ poles, Hol (f - ∑ p, F p) y := by
    intro y hy
    have hy' : site y ∈ U := Classical.byContradiction hy
    have h₁ : Hol (∑ p, F p) y := by
      rw [show (∑ p, F p) = fun z => ∑ p, F p z by ext; simp]
      exact ContMDiffAt.sum fun p _ => hol_section (s p) (hu p hy')
    exact (ho y hy').sub h₁
  have hg : ∀ y ∈ poles, Extends (f - ∑ p, F p) y := by
    intro y hy
    let p : poles := ⟨y,hy⟩
    rw [← Finset.sum_erase_add _ F (Finset.mem_univ p),add_comm,← sub_sub]
    apply (h p).sub
    refine Extends.sum _ _ fun z hz => Hol.extendsAt (hol_section (s z) ?_)
    exact away_iff.mpr fun e => (Finset.mem_erase.mp hz).1 (Subtype.ext e.symm)
  obtain ⟨c,hc⟩ := constant_off hS hf hg
  let t (p : poles) : Γ(X, U) := actualPoleRestrict (hu p) (s p)
  refine ⟨affineGroundConstants q U c + ∑ p, t p,fun y hy => ?_⟩
  have he := hc y (fun hny => hny hy)
  rw [Pi.sub_apply,Finset.sum_apply] at he
  have ha (p : poles) : ev y.point U (in_open.mp hy) (t p) = F p y := by
    have ht := read_restrict (hu p) (s p) hy
    rwa [readSection,dite_eq_left (in_open.mp hy)] at ht
  rw [readSection,dite_eq_left (in_open.mp hy),map_add,map_sum,
    actualMarkedOpenEvaluation_ground q y.point y.ground,← he]
  simp_rw [ha]
  exact sub_add_cancel _ _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
