import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeConnection

/-! One- and two-form evaluations used in the curvature formula. -/

noncomputable section
set_option autoImplicit false

open Matrix Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open ExteriorAlgebra

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def valueOne (u : V) : Forms V →ₗ[ℂ] ℂ :=
  (readExterior ![u]).comp holMap.toLinearMap

def valueTwo (u v : V) : Forms V →ₗ[ℂ] ℂ :=
  (readExterior ![u,v]).comp holMap.toLinearMap

theorem valueOne_apply (a : V →L[ℂ] ℂ) (u : V) :
    valueOne u (ι ℂ a) = a u := by
  change readExterior ![u] (holMap (ι ℂ a)) = _
  rw [holMap_ι]
  have h := readExterior_simple ![u] ![a.restrictScalars ℝ]
  simp only [ιMulti_apply,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one,
    Matrix.det_fin_one,Matrix.of_apply] at h
  exact h

theorem read_two_real (a b : V →L[ℝ] ℂ) (u v : V) :
    readExterior ![u,v] (ι ℂ a * ι ℂ b) = a u * b v - a v * b u := by
  have h := readExterior_simple ![u,v] ![a,b]
  simp only [ιMulti_apply,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one,
    Matrix.det_fin_two,Matrix.of_apply] at h
  exact h

theorem valueTwo_mul {a b : Forms V} (ha : a ∈ ⋀[ℂ]^1 (V →L[ℂ] ℂ))
    (hb : b ∈ ⋀[ℂ]^1 (V →L[ℂ] ℂ)) (u v : V) :
    valueTwo u v (a * b) = valueOne u a * valueOne v b - valueOne v a * valueOne u b := by
  rw [exteriorPower,pow_one] at ha hb
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨q,rfl⟩ := hb
  simp only [valueOne_apply]
  change readExterior ![u,v] (holMap (ι ℂ p * ι ℂ q)) = _
  rw [map_mul,holMap_ι,holMap_ι,read_two_real]
  rfl

theorem read_slot (w : V →L[ℝ] ℝ) (M : Mat V)
    (h : ∀ i j, M i j ∈ ⋀[ℂ]^1 (V →L[ℂ] ℂ)) (u v : V) (i j : Fin 4) :
    readExterior ![u,v] (slot w M i j) =
      (w u : ℂ) * valueOne v (M i j) - (w v : ℂ) * valueOne u (M i j) := by
  obtain ⟨a,ha⟩ := (show M i j ∈ LinearMap.range (ι ℂ) from
    by simpa only [exteriorPower,pow_one] using h i j)
  rw [slot,Matrix.of_apply,← ha,holMap_ι,valueOne_apply,valueOne_apply,read_two_real]
  rfl

theorem valueTwo_square (M : Mat V) (h : ∀ i j, M i j ∈ ⋀[ℂ]^1 (V →L[ℂ] ℂ))
    (u v : V) (i j : Fin 4) :
    valueTwo u v ((M ^ 2) i j) =
      (M.map (valueOne u) * M.map (valueOne v) - M.map (valueOne v) * M.map (valueOne u)) i j := by
  simp only [pow_two,Matrix.mul_apply,Matrix.sub_apply,Matrix.map_apply,map_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => valueTwo_mul (h i k) (h k j) u v

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
