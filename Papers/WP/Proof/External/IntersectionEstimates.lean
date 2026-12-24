import Papers.WP.Proof.Intersection.TwoPointEstimate
import Papers.WP.Proof.Statements.IntersectionInterface
import Papers.WP.Proof.Intersection.OnePoint

/-! Stage-one deferred classical intersection estimates.

Source: Delecroix--Goujard--Zograf--Zorich, SIGMA 16 (2020), 086,
https://sigma-journal.com/2020/086/sigma20-086.pdf, §1, equations (4), (6).
The correlators are uniquely determined by the classical bases and Virasoro laws
(DGZZ pp.2--3). Numerical uniqueness is proved in `Intersection/Uniqueness.lean`.
The one-point formula below is now derived from the independently registered
first KdV identity in `Intersection/OnePoint.lean`; KdV is now proved from
the constructed numerical tau theory. The two-point bound uses that same
identity via the exact normalized coefficient and finite-difference recurrences.
The paper's normalization C differs by a positive factor depending only on (g,n),
so the two-point comparison is unchanged. No new result of the target paper is
assumed here. The geometric instance of PsiTheory remains deferred.

One-point also appears in Liu--Xu, arXiv:1103.5136v2, p.3.
Both numerical theorems now have proofs with no deferred mathematical roots.
Actual geometric realization remains a separate obligation.
-/
noncomputable section
namespace WP

/- Known one-point formula, cited at PDF pp.53,71; interface specialization. -/
/- Blueprint label(s): ext:one-point
Paper v3: external [PDF 53]
Status: NUMERICAL_PROOF_COMPLETE; geometric realization OPEN
-/
@[blueprint "ext:one-point"]
theorem one_point (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    pure P g [3*g-2] = 1/((24 : ℝ)^g*g.factorial) := by
  exact one_point_from_kdv P g hg

/- Published two-point bound [19, Eq.(6)], paper Appendix B; interface specialization. -/
/- Blueprint label(s): ext:two-point
Paper v3: external [PDF 69]
Status: NUMERICAL_PROOF_COMPLETE; geometric realization OPEN
-/
@[blueprint "ext:two-point"]
theorem two_point (P : PsiTheory) (g d₁ d₂ : ℕ) (hg : 1 ≤ g)
    (hd : d₁+d₂ = 3*g-1) : pureC P g [d₁,d₂] ≤ pureC P g [0,3*g-1] := by
  exact WP.two_point_from_kdv P g d₁ d₂ hg hd

end WP
