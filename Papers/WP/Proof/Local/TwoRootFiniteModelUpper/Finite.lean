import Papers.WP.Proof.Local.TwoRootKernelLimit.UniformUpper

/-! Finite upper-limit synthesis with the actual reciprocal slot factors.
No convergence result is assumed for a paper statistic. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Classical ENNReal BigOperators Topology
namespace WP.V5.Stage1.PairModelUpper

/-- A finite family of genuine eventual NN upper estimates has the same
upper estimate for its full sum, with no cardinal prefactor in the limit. -/
theorem eventual_finset_sum_upper {iota : Type*} (s : Finset iota)
    (A : iota→ℕ→ℝ≥0∞) (B : iota→ℝ≥0∞)
    (h : ∀i∈s,∀eps : ℝ,0<eps→∀ᶠm in atTop,A i m≤B i+ENNReal.ofReal eps) :
    ∀eps : ℝ,0<eps→∀ᶠm in atTop,
      (∑i∈s,A i m)≤(∑i∈s,B i)+ENNReal.ofReal eps:=by
  classical
  induction s using Finset.induction_on with
  | empty=>
    intro eps _heps
    exact Filter.Eventually.of_forall (fun _=>by simp)
  | @insert i s hi ih=>
    intro eps heps
    have half : 0<eps/2:=half_pos heps
    have hhead:=h i (Finset.mem_insert_self _ _) (eps/2) half
    have htail:=ih (fun a ha=>h a (Finset.mem_insert_of_mem ha)) (eps/2) half
    filter_upwards [hhead,htail] with m hm hn
    simp only [Finset.sum_insert hi]
    calc
      _≤(B i+ENNReal.ofReal (eps/2))+((∑a∈s,B a)+ENNReal.ofReal (eps/2)):=
        add_le_add hm hn
      _=(B i+∑a∈s,B a)+(ENNReal.ofReal (eps/2)+ENNReal.ofReal (eps/2)):=by ac_rfl
      _=_:=by
        congr 1
        rw [←ENNReal.ofReal_add half.le half.le]
        congr 1
        ring

/-- The genuine reciprocal factorial coefficients are at most one;
keeping them does not change the arbitrary-epsilon upper-limit rule. -/
theorem eventual_unit_weight_upper (c : ℝ≥0∞) (hc : c≤1)
    (A : ℕ→ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀eps : ℝ,0<eps→∀ᶠm in atTop,A m≤B+ENNReal.ofReal eps) :
    ∀eps : ℝ,0<eps→∀ᶠm in atTop,c*A m≤c*B+ENNReal.ofReal eps:=by
  intro eps heps
  filter_upwards [h eps heps] with m hm
  calc
    _≤c*(B+ENNReal.ofReal eps):=mul_le_mul' le_rfl hm
    _=c*B+c*ENNReal.ofReal eps:=mul_add _ _ _
    _≤c*B+1*ENNReal.ofReal eps:=add_le_add le_rfl (mul_le_mul' hc le_rfl)
    _=_:=by rw [one_mul]

end WP.V5.Stage1.PairModelUpper
