import Papers.WP.Proof.Geometry.ActualFermiNeumann.NeumannZeroMode
import Papers.WP.Proof.Geometry.ActualFiniteCutQuotientSurface

/-! The literal finite cut supplies ALL normal domain geometry required by
the approved Neumann realization. No cut-to-star estimate or essential gap
is assumed. The finite cut, its actual subgroup, area and weak form are fixed. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open ClassicalTargets

variable (Delta : Subgroup SL(2, ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
  (hf : OrbitSurface.area Delta univ ≠ ⊤) (F : Finset (Classes.Primitive Delta))
  (hs : ∀ c ∈ F, InjOn
    (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
  (z : ℍ) (hz : z ∈ cutOpen Delta F)

include hf hs hd in
/-- The SAME actual finite-cut domain admits the actual full-H1 Neumann
operator. The operator is only a proof witness; no chosen admitted operator
is hidden in the TYPE. Constants are genuine L2 zero modes. -/
theorem actual_finite_cut_neumann_with_constants :
    ∃ A : DomainL2 (pieceGroup Delta F z) (pieceDomain Delta F z) →ₗ.[ℂ]
        DomainL2 (pieceGroup Delta F z) (pieceDomain Delta F z),
      IsSelfAdjoint A ∧
      (∀ v : A.domain, 0 ≤ (inner ℂ
        (v : DomainL2 (pieceGroup Delta F z) (pieceDomain Delta F z)) (A v)).re) ∧
      (∀ v : DomainL2 (pieceGroup Delta F z) (pieceDomain Delta F z),
        domainOperatorEnergy (pieceGroup Delta F z) (pieceDomain Delta F z) A v =
          neumannFormEnergy (pieceGroup Delta F z) (pieceDomain Delta F z)
            (pieceDomain_interior_nonempty Delta F z hz) v) ∧
      (∀ v : DomainL2 (pieceGroup Delta F z) (pieceDomain Delta F z),
        neumannFormEnergy (pieceGroup Delta F z) (pieceDomain Delta F z)
          (pieceDomain_interior_nonempty Delta F z hz) v = 0 ↔ v ∈ A.ker) ∧
      (∀ (c : ℂ) (hc : MemLp (fun _ : Space (pieceGroup Delta F z) (pieceDomain Delta F z) => c)
          2 (canonicalArea (pieceGroup Delta F z) (pieceDomain Delta F z))),
        hc.toLp (fun _ => c) ∈ A.ker) := by
  exact actual_neumann_with_constant_zero_modes (pieceGroup Delta F z) (pieceDomain Delta F z)
    (pieceDomain_interior_nonempty Delta F z hz)
    (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z)
    (pieceDomain_geodesicallyConvex Delta F z)
    (pieceDomain_locallyGeodesicBoundary Delta F hs hd z hz)
    (pieceDomain_finite_area Delta hf F z hz)

end WP.V5.Stage1.FermiCollar
