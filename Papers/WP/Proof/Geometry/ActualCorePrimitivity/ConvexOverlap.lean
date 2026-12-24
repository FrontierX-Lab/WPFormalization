import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace WP.V5.Stage1.BoundaryPrimitive
open Set

/-- Two genuine planar convex domains sharing a nontrivial vertical
segment and having interior points on its SAME positive side have
overlapping interiors. Hahn--Banach would otherwise separate them by that
same vertical line, contradicting the strict positive-side witnesses. -/
theorem same_side_convex_interiors_meet (S T : Set ℂ) (hS : Convex ℝ S) (hT : Convex ℝ T)
    (h0S : 0 ∈ S) (h0T : 0 ∈ T) (q : ℂ) (hqRe : q.re = 0) (hqIm : q.im ≠ 0)
    (hqS : q ∈ S) (hqT : q ∈ T) (pS pT : ℂ)
    (hpS : pS ∈ interior S) (hpT : pT ∈ interior T) (hpSRe : 0 < pS.re) (hpTRe : 0 < pT.re) :
    (interior S ∩ interior T).Nonempty := by
  by_contra hempty
  have hd : Disjoint (interior S) (interior T) :=
    Set.disjoint_left.mpr (fun x hx hy => hempty ⟨x, hx, hy⟩)
  obtain ⟨f, u, hfS, hfT⟩ := geometric_hahn_banach_open_open hS.interior isOpen_interior
    hT.interior isOpen_interior hd
  have hclS : S ⊆ closure (interior S) := by
    rw [hS.closure_interior_eq_closure_of_nonempty_interior ⟨pS, hpS⟩]
    exact subset_closure
  have hclT : T ⊆ closure (interior T) := by
    rw [hT.closure_interior_eq_closure_of_nonempty_interior ⟨pT, hpT⟩]
    exact subset_closure
  have hweakS (x : ℂ) (hx : x ∈ S) : f x ≤ u :=
    closure_minimal (fun y hy => (hfS y hy).le) (isClosed_le f.continuous continuous_const) (hclS hx)
  have hweakT (x : ℂ) (hx : x ∈ T) : u ≤ f x :=
    closure_minimal (fun y hy => (hfT y hy).le) (isClosed_le continuous_const f.continuous) (hclT hx)
  have hu : u = 0 := by
    have hs := hweakS 0 h0S
    have ht := hweakT 0 h0T
    simp only [map_zero] at hs ht
    exact le_antisymm ht hs
  have hfq : f q = 0 := by
    exact le_antisymm (hu ▸ hweakS q hqS) (hu ▸ hweakT q hqT)
  have hq : q = q.im • Complex.I := by
    apply Complex.ext <;> simp [hqRe]
  have hfqmul : q.im * f Complex.I = 0 := by
    have hh := hfq
    rw [hq, map_smul] at hh
    simpa only [smul_eq_mul] using hh
  have hfI : f Complex.I = 0 := (mul_eq_zero.mp hfqmul).resolve_left hqIm
  have hf (z : ℂ) : f z = z.re * f 1 := by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    calc
      f z = f (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg f hz
      _ = _ := by simp only [map_add, map_smul, hfI, smul_eq_mul, mul_zero, add_zero]
  have hs : pS.re * f 1 < 0 := by
    have hh := hfS pS hpS
    rw [hf pS, hu] at hh
    exact hh
  have ht : 0 < pT.re * f 1 := by
    have hh := hfT pT hpT
    rw [hf pT, hu] at hh
    exact hh
  have hn : f 1 < 0 := by
    by_contra h
    exact hs.not_ge (mul_nonneg hpSRe.le (le_of_not_gt h))
  have hp : 0 < f 1 := pos_of_mul_pos_right ht hpTRe.le
  exact hn.not_ge hp.le

end WP.V5.Stage1.BoundaryPrimitive
