import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicAxisBoundProbe

/-! Isolate one residual coefficient among lists of the same size and excess. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound

open Universal

open WP.Analysis.DifferentialPolynomials Slope Polynomial
local notation "P" => topologicalPsiTheory
variable {g m : ℕ}

theorem determine_residual (hg : 3 ≤ g) (H : Tests g) (p : List ℕ)
    (ha : p.length ≤ (g - 1) / 2) (hp : m + p.sum = 3 * g - 3 + p.length)
    (d : List ℤ) (hd : ∀ i ∈ d, 2 ≤ i) (hs : d.sum = (m : ℤ) + d.length)
    (ih : ∀ e : List ℤ, e.length < d.length → defect P g (p.map Int.ofNat ++ e) = 0)
    (hh : ∀ e : List ℤ, (∀ i ∈ e, 2 ≤ i) → e.length = d.length →
      Slope.excess e = Slope.excess d → e.sum = d.sum →
      defect P g (p.map Int.ofNat ++ e) ≠ 0 → d.Perm e) :
    defect P g (p.map Int.ofNat ++ d) = 0 := by
  obtain ⟨v,hv,hp'⟩ := represented m d hd hs
  have h := congrArg (fun q => ((ray q).coeff d.length).coeff (Slope.excess d))
    (cancel hg H p ha hp)
  simp only [map_sum,finsetSum_coeff,map_zero,coeff_zero] at h
  change ∑ l ∈ backgrounds m, readout g p d.length (Slope.excess d) l = 0 at h
  rw [Finset.sum_eq_single_of_mem v hv] at h
  · have ht : Slope.excess (degrees v) = Slope.excess d := (hp'.symm.filter _).length_eq
    rw [readout_exact _ _ _ _ hp'.length_eq.le,ite_eq_left ⟨hp'.length_eq.symm,ht⟩] at h
    have hne : symmetryFactor v ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      positivity
    have he :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (magnitude_ne _))).resolve_right hne
    exact (defect_perm P g _ _ (hp'.append_left _)).trans he
  intro l hl hn
  by_contra h'
  have he : defect P g (p.map Int.ofNat ++ degrees l) ≠ 0 := by
    intro he
    have hz : signed P g (p ++ backgroundDegrees l) = 0 := by
      rw [signed,List.map_append]
      exact he
    exact h' (by simp [readout,entry,hz])
  have hlen : d.length ≤ (degrees l).length := le_of_not_gt fun ht => he (ih _ ht)
  rw [readout_exact _ _ _ _ hlen] at h'
  split at h'
  next ht =>
    have hu := degrees_sum l hl
    exact hn (degrees_inj _ _ ((hh _ (degrees_bound _) ht.1 ht.2 (by omega) he).symm.trans hp'))
  contradiction

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound
