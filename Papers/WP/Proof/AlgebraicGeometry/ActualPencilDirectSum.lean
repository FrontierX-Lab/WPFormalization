import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFibrePieces

/-! A direct sum decomposition in each fibre, over arbitrary scalar rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace Table

local notation "P" => MvPolynomial Bool R

variable [Fintype ι] [DecidableEq ι] {o : ι} [Algebra ℂ R] (p : Coord d o →ₐ[ℂ] R)

local notation "π" => Carrier.coordinates (universal_good d o) (MvPolynomial.map p.toRingHom)

theorem grade_indep : iSupIndep (grade p) := by
  rw [iSupIndep_def]
  intro n
  rw [Submodule.disjoint_def]
  intro x hx h
  apply (π).injective
  rw [map_zero]
  funext i
  rw [Pi.zero_apply]
  have a := (grade_iff p).mp hx i
  by_cases hi : n < d i
  · exact a.2 hi
  suffices ∀ y ∈ ⨆ m, ⨆ (_ : m ≠ n), grade p m,
      homogeneousComponent (n - d i) (π y i) = 0 by
    exact (homogeneousComponent_eq_self a.1).symm.trans (this x h)
  intro y hy
  have add (u v : Fibre p)
      (hu : homogeneousComponent (n - d i) (π u i) = 0)
      (hv : homogeneousComponent (n - d i) (π v i) = 0) :
      homogeneousComponent (n - d i) (π (u + v) i) = 0 := by
    rw [map_add, Pi.add_apply, map_add, hu, hv, add_zero]
  refine Submodule.iSup_induction
    (motive := fun u => homogeneousComponent (n - d i) (π u i) = 0)
    _ hy (fun m z hz => ?_) (by simp) add
  refine Submodule.iSup_induction
    (motive := fun u => homogeneousComponent (n - d i) (π u i) = 0)
    _ hz (fun hm w hw => ?_) (by simp) add
  have b := (grade_iff p).mp hw i
  by_cases hj : m < d i
  · rw [b.2 hj, map_zero]
  rw [homogeneousComponent_of_mem (show π w i ∈ homogeneousSubmodule Bool R (m - d i)
    from b.1), ite_eq_right (by omega)]

theorem grade_top : ⨆ n, grade p n = ⊤ := by
  apply top_unique
  intro x _
  let term (i : ι) (n : ℕ) := (π).symm
    (fun j => if j = i then homogeneousComponent n (π x i) else 0)
  have hterm (i : ι) (n : ℕ) : term i n ∈ grade p (d i + n) := by
    rw [grade_iff]
    intro j
    simp only [term, LinearEquiv.apply_symm_apply]
    split
    · next hj =>
        subst j
        refine ⟨?_, by omega⟩
        rw [Nat.add_sub_cancel_left]
        exact homogeneousComponent_mem _ _
    · exact Shift.zero _ _
  have he : x = ∑ i, ∑ n ∈ Finset.range ((π x i).totalDegree + 1), term i n := by
    apply (π).injective
    funext j
    simp only [map_sum, Finset.sum_apply, term, LinearEquiv.apply_symm_apply]
    rw [Finset.sum_eq_single j]
    · simp [sum_homogeneousComponent]
    · exact fun k _ hk => by simp [Ne.symm hk]
    · simp
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun n _ =>
    (le_iSup (grade p) (d i + n)) (hterm i n)

@[instance_reducible] def grading (ho : d o = 0) : GradedAlgebra (grade p) := by
  let _ : SetLike.GradedMonoid (grade p) := {
    one_mem := grade_one p ho
    mul_mem := fun {_ _ _ _} ha hb => grade_mul p ha hb }
  exact (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (grade_indep p) (grade_top p)).gradedAlgebra

end Table

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
