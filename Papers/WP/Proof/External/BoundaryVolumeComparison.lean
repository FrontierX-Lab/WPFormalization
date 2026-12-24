import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper
import Papers.WP.Proof.External.WeilPeterssonGeometry

/-! Classical uniform boundary comparison, only in the missing genus-zero scope.

Sources: Mirzakhani, J. Differential Geom. 94 (2013), printed p.279,
Lemma 3.2(2), equation (3.7); Shen--Wu, arXiv:2203.15681v4, PDF p.11,
Lemma 14(1). Both state the estimate uniformly over stable topological types.
The normalization is V(0,3)=1 and the physical boundary vector is L, so the
exponent is (sum L)/2. All lengths are nonnegative and n>=3 is essential.

The original target is proved from the actual mixed-bracket coefficient
monotonicity, the convergent nonnegative boundary weights, and the existing
volume-polynomial/KMZ bridge for the same PsiTheory and geometry family.
The normal geometry parameter does not supply an actual WP moduli construction.
No counting, moment, tail estimate or paper asymptotic is included.
-/
noncomputable section
universe u v
namespace WP.External

/- Mirzakhani's uniform estimate restricted to stable genus zero. -/
theorem wpVolume_genus_zero_boundary_upper (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (n : ℕ) (hn : 3 ≤ n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    wpVolume G 0 n L ≤ Real.exp ((∑ i, L i)/2) * cuspVolume G 0 n := by
  exact WP.wpVolume_genus_zero_boundary_upper_proof P G n hn L hL

end WP.External
