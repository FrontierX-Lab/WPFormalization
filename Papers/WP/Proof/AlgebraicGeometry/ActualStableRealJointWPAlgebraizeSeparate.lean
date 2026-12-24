import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeAssemble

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

theorem open_points (hr : 2 < 2 * g + n) (hU : (U : Set (X)).Nonempty) :
    {x : Surface hr C | site x ∈ U}.Infinite := by
  let hc := Surface.connected hr C
  obtain ⟨p⟩ := hc.toNonempty
  obtain ⟨y,_,hy⟩ := component_nonsingleton p
  let _ : Nontrivial (Surface hr C) := ⟨y,p,hy⟩
  intro h
  apply infinite_of_mem_nhds p _ (h.union (exceptional hr hU))
  filter_upwards with z
  exact Classical.em _

omit [Smooth C.prestable.projection] in
theorem separate_pair (hU : IsAffineOpen U) {x y : M} (hx : site x ∈ U) (hy : site y ∈ U)
    (h : x ≠ y) : ∃ s : Γ(X, U), readSection s x ≠ 0 ∧ readSection s y = 0 := by
  have ht : ∃ t : Γ(X, U), readSection t x ≠ readSection t y := by
    by_contra! he
    exact h (separated_by_sections hU (in_open.mp hx) (in_open.mp hy) he)
  obtain ⟨t,ht⟩ := ht
  refine ⟨t - affineGroundConstants q U (readSection t y),?_,?_⟩
  · rw [readSection,dite_eq_left (in_open.mp hx),map_sub,
      actualMarkedOpenEvaluation_ground q x.point x.ground]
    rw [readSection,dite_eq_left (in_open.mp hx)] at ht
    exact sub_ne_zero.mpr ht
  · rw [readSection,dite_eq_left (in_open.mp hy),map_sub,
      actualMarkedOpenEvaluation_ground q y.point y.ground,readSection,
      dite_eq_left (in_open.mp hy),sub_self]

theorem independent (hr : 2 < 2 * g + n) (hU : IsAffineOpen U)
    (hu : (U : Set (X)).Nonempty) (N : ℕ) :
    letI := actualOpenGroundAlgebra q U
    ∃ b : Fin N → Γ(X, U), LinearIndependent ℂ b := by
  classical
  let _ := actualOpenGroundAlgebra q U
  let e := Set.Infinite.natEmbedding _ (open_points hr hu)
  let u (i : Fin N) := (e i.val).val
  have hp (i : Fin N) : site (u i) ∈ U := (e i.val).property
  have hinj : Function.Injective u := fun i j h => Fin.ext (e.injective (Subtype.ext h))
  let a (i : Fin N) := actualMarkedOpenEvaluationAlgHom q (u i).point (u i).ground U
    (in_open.mp (hp i))
  have he (i j : Fin N) : ∃ s : Γ(X, U), i ≠ j → a i s ≠ 0 ∧ a j s = 0 := by
    by_cases hij : i = j
    · exact ⟨0,fun h => (h hij).elim⟩
    obtain ⟨s,hs,hs'⟩ := separate_pair hU (hp i) (hp j) (hinj.ne hij)
    rw [readSection,dite_eq_left (in_open.mp (hp i))] at hs
    rw [readSection,dite_eq_left (in_open.mp (hp j))] at hs'
    exact ⟨s,fun _ => ⟨hs,hs'⟩⟩
  choose s hs using he
  let b (i : Fin N) := ∏ j ∈ Finset.univ.erase i, s i j
  have hb (i : Fin N) : a i (b i) ≠ 0 := by
    dsimp [b]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj => (hs i j (Finset.mem_erase.mp hj).1.symm).1
  have hz (i j : Fin N) (h : j ≠ i) : a i (b j) = 0 := by
    dsimp [b]
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ i⟩) (hs j i h).2
  refine ⟨b,Fintype.linearIndependent_iff.mpr fun c hc i => ?_⟩
  have ha := congrArg (a i) hc
  rw [map_sum,map_zero,Finset.sum_eq_single i,map_smul,smul_eq_mul] at ha
  · exact (mul_eq_zero.mp ha).resolve_right (hb i)
  · intro j _ hj
    rw [map_smul,hz i j hj,smul_zero]
  · simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
