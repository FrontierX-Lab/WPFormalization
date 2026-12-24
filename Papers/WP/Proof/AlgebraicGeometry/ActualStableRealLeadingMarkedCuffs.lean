import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingContribution

/-! The actual marked single-cuff and nonseparating series give the two volume terms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

theorem erase_prod (L : List ℝ) (j : ℕ) (hj : j < L.length) :
    L.prod = L[j]! * (L.eraseIdx j).prod := by
  induction L generalizing j with
  | nil => simp at hj
  | cons x L ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.prod_cons, List.getElem!_cons_succ, List.eraseIdx_cons_succ]
      rw [ih j (Nat.lt_of_succ_lt_succ hj), mul_left_comm]

theorem choose_prod (p : ℕ → Bool) (L : List ℝ) :
    L.prod = (choose p L).prod * (choose (fun i => !p i) L).prod := by
  induction L generalizing p with
  | nil => simp [choose]
  | cons x L ih =>
    rw [List.prod_cons, ih (p ∘ Nat.succ)]
    cases e : p 0 <;> simp only [choose_cons, e, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.prod_cons, comp_def] <;> ring

def exterior (g j : ℕ) (L : List ℝ) (t : ℝ) : Description :=
  ⟨[t], [(g, t :: L.eraseIdx j)]⟩

def nonseparating (g : ℕ) (L : List ℝ) (z : ℝ × ℝ) : Description :=
  ⟨[z.1, z.2], [(g - 1, z.1 :: z.2 :: L)]⟩

def separating (g k : ℕ) (p : ℕ → Bool) (L : List ℝ) (z : ℝ × ℝ) : Description :=
  ⟨[z.1, z.2], [(k, z.1 :: choose p L), (g - k, z.2 :: choose (fun i => !p i) L)]⟩

def edge (x y : ℝ) (t : ℝ) := ENNReal.ofReal (fourMarkedBoundaryGap x y t)
def inside (x : ℝ) (z : ℝ × ℝ) := edge x 0 (total z)

theorem measurable_edge (x y : ℝ) : Measurable (edge x y) :=
  (fourMarkedBoundaryGap_measurable x y).ennreal_ofReal

theorem measurable_inside (x : ℝ) : Measurable (inside x) :=
  (measurable_edge x 0).comp (show Measurable total from measurable_fst.add measurable_snd)

namespace Fixed

variable {S : Fixed} {σ : S.Q → S.X} (hσ : Measurable σ) (hr : RightInverse σ S.proj)
    {g j k : ℕ} {x : ℝ} {L : List ℝ} {f : S.X → ℝ≥0∞}

include hσ hr in
theorem exterior_term (hx : 0 < x) (hj : j < L.length)
    (A : S.Presented ray (exterior g j L) (edge x L[j]!) f) :
    S.Contribution σ L.prod f (rawCuff g j x L) := by
  refine A.contribution (measurable_edge _ _) hσ hr
    (fun t => L[j]! * (fourMarkedBoundaryGap x L[j]! t * mass g (t :: L.eraseIdx j)))
    ?_ (fun _ => by rw [rawCuff, integral_const_mul])
  filter_upwards [ray_pos] with t ht
  simp only [exterior, Description.content, edge, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le,
    ENNReal.toReal_ofReal (fourMarkedBoundaryGap_nonneg _ _ _ hx.le)]
  rw [erase_prod _ _ hj, ← volumeAt_mass, List.prod_cons]
  ring

include hσ hr in
theorem nonseparating_term (hx : 0 < x)
    (A : S.Presented quadrant (nonseparating g L) (inside x) f) :
    S.Contribution σ L.prod f (rawLoop g x L) := by
  refine A.contribution (measurable_inside _) hσ hr
    (fun z => fourMarkedBoundaryGap x 0 (total z) * mass (g - 1) (z.1 :: z.2 :: L))
    ?_ (fun hi => integral_prod _ hi)
  filter_upwards [quadrant_pos] with z hz
  simp only [nonseparating, Description.content, inside, edge, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hz.1.le,
    ENNReal.toReal_ofReal hz.2.le,
    ENNReal.toReal_ofReal (fourMarkedBoundaryGap_nonneg _ _ _ hx.le)]
  rw [← volumeAt_mass, List.prod_cons, List.prod_cons]
  ring

include hσ hr in
theorem separating_term (hx : 0 < x) (p : ℕ → Bool)
    (A : S.Presented quadrant (separating g k p L) (inside x) f) :
    S.Contribution σ L.prod f (rawParts g k p x L) := by
  refine A.contribution (measurable_inside _) hσ hr
    (fun z => fourMarkedBoundaryGap x 0 (total z) * (mass k (z.1 :: choose p L) *
      mass (g - k) (z.2 :: choose (fun i => !p i) L))) ?_ (fun hi => integral_prod _ hi)
  filter_upwards [quadrant_pos] with z hz
  simp only [separating, Description.content, inside, edge, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hz.1.le,
    ENNReal.toReal_ofReal hz.2.le,
    ENNReal.toReal_ofReal (fourMarkedBoundaryGap_nonneg _ _ _ hx.le)]
  rw [choose_prod p L, ← volumeAt_mass, ← volumeAt_mass, List.prod_cons, List.prod_cons]
  ring

end Fixed

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
