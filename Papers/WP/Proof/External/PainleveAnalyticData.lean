import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCCHData

/-! Mature analytic Painleve I data, isolated from the new WP proofs.

PI-CONTOUR: GIKM arXiv:1002.3634v3, printed pp.2,7-13, Eqs.(1.3),(1.7),
(2.3)-(2.9),(2.14),(2.25),(2.29)-(2.33),(2.40)-(2.45). The contour uses
5g-2 from the defining Eq.(2.14), not the inconsistent exponent printed in
(2.26). Its radius is fixed before a uniform-in-g error constant. All
algebraic and jump truncation constants may depend on the fixed order.

PI-BOREL: CCH arXiv:1310.5330v2, Theorem2, Proposition3(i),(ii), Lemma17(c),(f),
printed pp.3,4,12. The chosen single-valued slit continuation and exact
zero-parameter positive-real off-ray formula include ordinary monodromy/
identity-principle corollaries, not verbatim source statements. Native
analyticity is quantified with angular margins, not one radius up to a sector
boundary. The Stokes multiplier remains symbolic.

The CCH Nonempty assertion is proved below by the actual slit Borel and native
parameter construction. The original GIKM construction uses these CCH data. -/
noncomputable section
namespace WP.External.PainleveAnalytic

/- Classical Borel germ/continuation and native exact representation data. -/
@[blueprint "ext:painleve-borel"]
theorem exists_cch_data : Nonempty CCHData := by
  exact WP.Analysis.PainleveCCHActual.actualCCHData_nonempty

end WP.External.PainleveAnalytic
