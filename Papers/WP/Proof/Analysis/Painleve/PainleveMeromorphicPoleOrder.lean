import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Tactic

noncomputable section
namespace WP.Analysis.PainlevePole
open Filter
open scoped Topology

/-- If a singularity is already known to be meromorphic, the actual PI equation
forces every pole to have order two. This does not supply meromorphic continuation. -/
theorem meromorphic_pole_order {f : ℂ → ℂ} {p : ℂ}
    (hf : MeromorphicAt f p) (hp : meromorphicOrderAt f p < 0)
    (hode : ∀ᶠ z in 𝓝[≠] p, deriv (deriv f) z = 6 * f z ^ 2 - 6 * z) :
    meromorphicOrderAt f p = (-2 : ℤ) := by
  lift meromorphicOrderAt f p to ℤ using hp.ne_top with n hn
  have hnneg : n < 0 := by exact_mod_cast hp
  have hd₁ := meromorphicOrderAt_deriv_eq_sub_one
    (by exact_mod_cast (ne_of_lt hnneg) : (n : ℂ) ≠ 0) hn.symm
  have hd₂ := meromorphicOrderAt_deriv_eq_sub_one
    (by exact_mod_cast (by omega : n - 1 ≠ 0) : ((n - 1 : ℤ) : ℂ) ≠ 0) hd₁
  have hsq : meromorphicOrderAt (fun z => 6 * f z ^ 2) p = ((2 * n : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt ((6 : ℂ) • f ^ 2) p = _
    rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num),
      meromorphicOrderAt_pow hf, ← hn]
    norm_cast
  have hg : AnalyticAt ℂ (fun z : ℂ => -(6 * z)) p := by fun_prop
  have hlt : meromorphicOrderAt (fun z => 6 * f z ^ 2) p <
      meromorphicOrderAt (fun z : ℂ => -(6 * z)) p := by
    apply lt_of_lt_of_le _ hg.meromorphicOrderAt_nonneg
    rw [hsq]
    exact_mod_cast (by omega : 2 * n < 0)
  have hrhs := meromorphicOrderAt_add_eq_left_of_lt hg.meromorphicAt hlt
  have ho := meromorphicOrderAt_congr hode
  change meromorphicOrderAt (deriv (deriv f)) p =
    meromorphicOrderAt ((fun z => 6 * f z ^ 2) + fun z : ℂ => -(6 * z)) p at ho
  rw [hrhs, hsq, hd₂] at ho
  have hnum : n - 1 - 1 = 2 * n := WithTop.coe_inj.mp ho
  have : n = -2 := by omega
  simp [this]

end WP.Analysis.PainlevePole
