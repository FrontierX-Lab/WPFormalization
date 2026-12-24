import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterResidue

/-! Algebraic closedness by lifting a polynomial and solving pointwise. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

variable {I : Type} (l : Ultrafilter I)


open Polynomial

theorem quotient_surjective :
    Function.Surjective (Germ.coeRingHom (R := ℂ) (l : Filter I)) := by
  intro x
  induction x using Germ.inductionOn with
  | _ f => exact ⟨f, rfl⟩

theorem solve (p : Polynomial (FieldOf l)) (h : 0 < p.natDegree) :
    ∃ x, p.eval x = 0 := by
  classical
  let m := Germ.coeRingHom (R := ℂ) (l : Filter I)
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective m (quotient_surjective l) p
  let d := (q.map m).natDegree
  let e := fun i : I => Pi.evalRingHom (fun _ : I => ℂ) i
  have hd : ∀ᶠ i in (l : Filter I), q.coeff d i ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro hz
    have hz' : m (q.coeff d) = 0 := (Germ.coe_eq.mpr hz).trans Germ.coe_zero
    have hm : q.map m ≠ 0 := ne_of_apply_ne natDegree (by rw [natDegree_zero]; exact h.ne')
    exact leadingCoeff_ne_zero.mpr hm ((coeff_map m d).trans hz')
  have hs : ∀ᶠ i in (l : Filter I), ∃ z, (q.map (e i)).eval z = 0 := by
    filter_upwards [hd] with i hi
    have hd' : (q.map (e i)).coeff d ≠ 0 := by rw [coeff_map]; exact hi
    exact IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp
      (lt_of_lt_of_le h (le_natDegree_of_ne_zero hd'))).ne'
  let a : I → ℂ := fun i => if hi : ∃ z, (q.map (e i)).eval z = 0 then hi.choose else 0
  refine ⟨m a, ?_⟩
  rw [eval_map, eval₂_hom]
  refine Eq.trans (Germ.coe_eq.mpr ?_) Germ.coe_zero
  filter_upwards [hs] with i hi
  change e i (q.eval a) = 0
  rw [← eval₂_hom, ← eval_map]
  change (q.map (e i)).eval (a i) = 0
  simpa only [a, dite_eq_left hi] using hi.choose_spec

instance closed : IsAlgClosed (FieldOf l) :=
  IsAlgClosed.of_exists_root _ fun p _ hp =>
    solve l p hp.natDegree_pos


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra
