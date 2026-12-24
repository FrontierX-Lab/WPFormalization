import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspDifferentiate

/-! Uniform estimates to every base order with no loss of radius. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s

variable {n : ℕ} {R : E × ℂ → ℝ} [FiniteDimensional ℝ E]

theorem linear_jet (hr : 0 < r) (hu : Regular a s r u) (h : Varies a s r u)
    (hv : Regular a s r v) (hl : Limited a s r v) (he : Linearized a s r u v R)
    (hd : ∀ k < n, ∀ b, Jet a s r k (baseDir b u)) (hR : Jet a s r n R) :
    Jet a s r n v := by
  induction n generalizing v R with
  | zero => exact ⟨hv, hl⟩
  | succ n ih =>
    have hd' : ∀ k < n, ∀ b, Jet a s r k (baseDir b u) :=
      fun k hk => hd k (Nat.lt_succ_of_lt hk)
    have hv' := ih hv hl he hd' hR.previous
    have hw := linear_varies hr h hv hl hR.limited hR.varies he
    refine ⟨hv', hw, fun b => ?_⟩
    exact ih (hv.base b) (hw.limited hv b) (he.base hu hv hR.regular b) hd'
      ((hR.base b).add ((hd n (Nat.lt_succ_self _) b).mul (hv'.add hR.previous)))

theorem all_base_jets (hr : 0 < r) (hu : Regular a s r u)
    (hc : ∀ y ∈ K, CompleteDisk r (fun z => u (y, z))) (n : ℕ) (b : E) :
    Jet a s r n (baseDir b u) := by
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    exact linear_jet hr hu (family_varies hr hu hc) (hu.base b) (first_variation hr hu hc b)
      (complete_linearized hu hc b) ih (jet_zero a s r n)

def iteratedBase : List E → (E × ℂ → ℝ) → E × ℂ → ℝ
  | [], u => u
  | b :: bs, u => iteratedBase bs (baseDir b u)

omit [FiniteDimensional ℝ E] in
theorem Jet.iterate (bs : List E) (h : Jet a s r (n + bs.length) u) :
    Jet a s r n (iteratedBase bs u) := by
  induction bs generalizing u with
  | nil => exact h
  | cons b bs ih =>
    change Jet a s r (n + bs.length + 1) u at h
    exact ih (h.base b)

theorem all_base_directions (hr : 0 < r) (hu : Regular a s r u)
    (hc : ∀ y ∈ K, CompleteDisk r (fun z => u (y, z))) (b : E) (bs : List E) :
    Limited a s r (iteratedBase (b :: bs) u) ∧
      Varies a s r (iteratedBase (b :: bs) u) := by
  have h := Jet.iterate (n := 1) bs (all_base_jets hr hu hc (1 + bs.length) b)
  exact ⟨h.limited, h.varies⟩

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
