import Papers.WP.Proof.Local.MarkedClockModulus

/-! A common local oscillation bound controls every path relative to its initial value. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def oscillates (r ε : ℝ) : Set C(I, ℝ) :=
  {f | ∃ x y : I, dist x y ≤ r ∧ ε < dist (f x) (f y)}

theorem oscillates_open (r ε : ℝ) : IsOpen (oscillates r ε) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro f ⟨x,y,hxy,he⟩
  have h := isOpen_lt (continuous_const (y := ε))
    ((continuous_eval_const x).dist (continuous_eval_const y) :
      Continuous (fun g : C(I, ℝ) => dist (g x) (g y)))
  exact mem_of_superset (h.mem_nhds he) fun _ hg => ⟨x,y,hxy,hg⟩

theorem unit_path_chain {f : C(I, ℝ)} {r : ℝ} (h : f ∉ oscillates r 1)
    (n : ℕ) (x y : I) (hd : dist x y ≤ 2 ^ n * r) :
    dist (f x) (f y) ≤ 2 ^ n := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero,one_mul] at hd
    rw [pow_zero]
    exact le_of_not_gt fun he => h ⟨x,y,hd,he⟩
  | succ n ih =>
    let z : I := ⟨((x:ℝ) + y)/2,by
      constructor <;> linarith [x.property.1,x.property.2,y.property.1,y.property.2]⟩
    have h₁ : dist x z ≤ 2 ^ n * r ∧ dist z y ≤ 2 ^ n * r := by
      rw [pow_succ,Subtype.dist_eq,Real.dist_eq,abs_le] at hd
      simp only [Subtype.dist_eq,Real.dist_eq,z,abs_le]
      constructor <;> constructor <;> linarith
    refine (dist_triangle _ (f z) _).trans ((add_le_add (ih _ _ h₁.1) (ih _ _ h₁.2)).trans ?_)
    rw [pow_succ,mul_two]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
