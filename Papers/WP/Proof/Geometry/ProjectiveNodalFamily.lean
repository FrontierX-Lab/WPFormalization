import Papers.WP.Proof.Geometry.OnePointMobiusTopology
import Papers.WP.Proof.Geometry.ProjectiveQuadrupleTopology
import Mathlib.Topology.Constructions.SumProd

/-! A genuine projective one-parameter nodal curve in P¹ × P¹.
The finite-coordinate equation is x*y=t. All topologies are inherited from
the original one-point compactifications and products. -/

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Matrix OnePoint Set Topology

abbrev PLine := OnePoint ℂ

/-- The homogeneous equation X₁Y₁=t X₀Y₀, including both points at infinity. -/
def Equation (t : ℂ) (x y : PLine) : Prop :=
  x.elim (y = ((0 : ℂ) : PLine))
    (fun a => y.elim (a = 0) (fun b => a * b = t))

@[simp] theorem equation_finite (t x y : ℂ) :
    Equation t (x : PLine) (y : PLine) ↔ x * y = t := Iff.rfl

@[simp] theorem equation_infty_left (t : ℂ) (y : PLine) :
    Equation t ∞ y ↔ y = ((0 : ℂ) : PLine) := Iff.rfl

@[simp] theorem equation_infty_right (t : ℂ) (x : PLine) :
    Equation t x ∞ ↔ x = ((0 : ℂ) : PLine) := by
  cases x using OnePoint.rec <;> simp [Equation]

theorem equation_symm (t : ℂ) (x y : PLine) : Equation t x y ↔ Equation t y x := by
  cases x using OnePoint.rec <;> cases y using OnePoint.rec <;> simp [Equation, mul_comm]

theorem equation_zero (x y : PLine) :
    Equation 0 x y ↔ x = ((0 : ℂ) : PLine) ∨ y = ((0 : ℂ) : PLine) := by
  cases x using OnePoint.rec <;> cases y using OnePoint.rec <;> simp [Equation, mul_eq_zero]

/-- The actual fiber, with the subspace topology in P¹ × P¹. -/
def Fiber (t : ℂ) := {p : PLine × PLine // Equation t p.1 p.2}

instance (t : ℂ) : TopologicalSpace (Fiber t) := inferInstanceAs (TopologicalSpace (Subtype _))
instance (t : ℂ) : T2Space (Fiber t) := inferInstanceAs (T2Space (Subtype _))

/-- The total space, with the subspace topology in C × (P¹ × P¹). -/
def Total := {p : ℂ × (PLine × PLine) // Equation p.1 p.2.1 p.2.2}

instance : TopologicalSpace Total := inferInstanceAs (TopologicalSpace (Subtype _))
instance : T2Space Total := inferInstanceAs (T2Space (Subtype _))

def parameter (p : Total) : ℂ := p.val.1

theorem continuous_parameter : Continuous parameter := continuous_fst.comp continuous_subtype_val

/-- The actual Möbius transformation x ↦ t/x, extended across zero and infinity. -/
def graphHomeomorph (t : ℂ) (ht : t ≠ 0) : PLine ≃ₜ PLine :=
  OnePointMobiusTopology.reciprocalHomeomorph.trans (Homeomorph.mulLeft₀ t ht).onePointCongr

@[simp] theorem graphHomeomorph_infty (t : ℂ) (ht : t ≠ 0) :
    graphHomeomorph t ht ∞ = ((0 : ℂ) : PLine) := by
  change (Homeomorph.mulLeft₀ t ht).onePointCongr
    (OnePointMobiusTopology.reciprocal (∞ : OnePoint ℂ)) = _
  rw [OnePointMobiusTopology.reciprocal_infty]
  change ((t * 0 : ℂ) : PLine) = _
  simp

@[simp] theorem graphHomeomorph_zero (t : ℂ) (ht : t ≠ 0) :
    graphHomeomorph t ht ((0 : ℂ) : PLine) = ∞ := by
  change (Homeomorph.mulLeft₀ t ht).onePointCongr
    (OnePointMobiusTopology.reciprocal ((0 : ℂ) : OnePoint ℂ)) = _
  rw [OnePointMobiusTopology.reciprocal_zero]
  rfl

theorem graphHomeomorph_finite (t : ℂ) (ht : t ≠ 0) (x : ℂ) (hx : x ≠ 0) :
    graphHomeomorph t ht (x : PLine) = ((t / x : ℂ) : PLine) := by
  change (Homeomorph.mulLeft₀ t ht).onePointCongr
    (OnePointMobiusTopology.reciprocal (x : PLine)) = _
  rw [OnePointMobiusTopology.reciprocal_coe x hx]
  rfl

def graphMatrix (t : ℂ) (ht : t ≠ 0) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, t; 1, 0] (by simpa [Matrix.det_fin_two] using ht)

theorem graphHomeomorph_eq_action (t : ℂ) (ht : t ≠ 0) (x : PLine) :
    graphHomeomorph t ht x = graphMatrix t ht • x := by
  cases x using OnePoint.rec with
  | infty => simp [graphMatrix, OnePoint.smul_infty_eq_ite]
  | coe x =>
    by_cases hx : x = 0
    · subst x; simp [graphMatrix, OnePoint.smul_some_eq_ite]
    · rw [graphHomeomorph_finite t ht x hx]
      simp [graphMatrix, OnePoint.smul_some_eq_ite, hx]

theorem equation_iff_graph (t : ℂ) (ht : t ≠ 0) (x y : PLine) :
    Equation t x y ↔ y = graphHomeomorph t ht x := by
  cases x using OnePoint.rec with
  | infty => simp
  | coe x =>
    by_cases hx : x = 0
    · subst x
      cases y using OnePoint.rec <;> simp [Equation, ht.symm]
    · rw [graphHomeomorph_finite t ht x hx]
      cases y using OnePoint.rec with
      | infty => simp [Equation, hx]
      | coe y =>
        simp only [equation_finite, OnePoint.coe_eq_coe]
        constructor
        · intro h
          apply (eq_div_iff hx).mpr
          simpa [mul_comm] using h
        · intro h
          rw [h]
          field_simp

/-- Every nonzero fiber is the genuine projective line, by the first projection. -/
def smoothFiberHomeomorph (t : ℂ) (ht : t ≠ 0) : PLine ≃ₜ Fiber t where
  toFun x := ⟨(x, graphHomeomorph t ht x), (equation_iff_graph t ht _ _).mpr rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl ((equation_iff_graph t ht _ _).mp p.property).symm
  continuous_toFun := (continuous_id.prodMk (graphHomeomorph t ht).continuous).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

@[simp] theorem smoothFiberHomeomorph_first (t : ℂ) (ht : t ≠ 0) (x : PLine) :
    (smoothFiberHomeomorph t ht x).val.1 = x := rfl

@[simp] theorem smoothFiberHomeomorph_inverse (t : ℂ) (ht : t ≠ 0) (p : Fiber t) :
    (smoothFiberHomeomorph t ht).symm p = p.val.1 := rfl

end WP.Geometry.ProjectiveNodal
