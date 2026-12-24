import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointAtlas

/-! Intrinsic marked and logarithmic Chern classes on the same real étale presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

open scoped DirectSum

abbrev Carrier (hr : 2 < 2 * g + n) := (charts hr).C.evenCohomologyRing
abbrev Top (hr : 2 < 2 * g + n) := (charts hr).C.evenClass (WP.dimension g n)
abbrev DegreeTwo (hr : 2 < 2 * g + n) := (charts hr).C.evenClass 1

def psi (hr : 2 < 2 * g + n) : Fin n → DegreeTwo hr :=
  (charts hr).psi (connections hr)

/-- The first Chern class of the second determinant difference of the logarithmic line. -/
def logarithmic (hr : 2 < 2 * g + n) : DegreeTwo hr :=
  (logarithmicConnection hr).firstChernQuotient

def marked (hr : 2 < 2 * g + n) (i : Fin n) : Carrier hr :=
  DirectSum.of (charts hr).C.evenClass 1 (psi hr i)

def kappa₁ (hr : 2 < 2 * g + n) : Carrier hr :=
  DirectSum.of (charts hr).C.evenClass 1 (logarithmic hr)

theorem psi_eq (T : ∀ k, (charts hr).X.Frames k)
    (D : ∀ k, OpenComplexLineConnection (charts hr).C
      ((charts hr).X.line k (T k))) : psi hr = (charts hr).X.realPsi T D :=
  (charts hr).psi_independent (connections hr) T D

theorem logarithmic_eq (T : (domains hr).DetFrames)
    (D : OpenComplexLineConnection (charts hr).C (Pieces.detReal (comparisons hr) T)) :
    logarithmic hr = D.firstChernQuotient := by
  let _ := finiteType hr
  exact Pieces.determinant_independent (comparisons hr) (frames hr) T
    (logarithmicConnection hr) D

theorem above_dimension (k : ℕ) (hk : 2 * WP.dimension g n < k) :
    IsZero ((charts hr).realCohomology k) :=
  (charts hr).above_dimension k hk

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
