import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTraceProduct

/-! The quotient of two genuine trace coefficients is the normalized upper square. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

local notation "SL₂" => SL(2, ℝ)
local notation "mD" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))
local notation "up" => ((0, 1, 0, 1) : Slot)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {l t : E → ℝ} {B : E → SL(2, ℝ)}

open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial.Classification

theorem normalized_lower {a b : Word} (v : Raw) (l : ℝ) (B : SL₂)
    (hl : 0 < l) (ha : v.val.hom a = proj (mD l)) (hb : proj B = v.val.hom b)
    (ht : 2 ≤ tr B) (hc : ¬Commute (v.val.hom a) (v.val.hom b)) : B 1 0 ≠ 0 := by
  let Γ := v.val.hom.range
  let _ : DiscreteTopology Γ := v.property.discrete
  have hp : 2 < |tr(mD l)| := (isAxial_mk_iff _).mp (isAxial_actual_positive_diagonal _ hl)
  have he : traceLength (mD l) = l :=
    (translationLength_eq_traceLength _ hp).symm.trans
      ((translationLength_diagonal _).trans (abs_of_pos hl))
  intro h
  have hB : B.val.mulVec (firstColumn 1) = (B 0 0) • firstColumn 1 := by
    ext k
    fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, firstColumn, h, smul_eq_mul]
  have H := commute_of_preserved_positive_line Γ (mD l) B 1 ⟨a, ha⟩ ⟨b, hb.symm⟩ ht
    (.inl ⟨by simp [he], he.symm ▸ hl⟩) _ hB
  rw [ha, ← hb] at hc
  exact hc (H.map proj)

def traceProbe (l : ℝ) (a b c : Word) (v : Raw) :=
  traceFilter (Real.exp l) (probeSequence (Real.exp l) (v.val.hom a) (v.val.hom b)
    (v.val.hom c))

theorem probe_product (l : ℝ) {a b : Word} {B : SL₂} (v : Raw)
    (ha : v.val.hom a = proj (mD l)) (hb : proj B = v.val.hom b) (c : Word) :
    traceProbe l a b c v = traceFactor (Real.exp l) * B 1 0 ^ 2 *
      Holonomy.test up (v.val.hom c) := by
  obtain ⟨C, hC⟩ := QuotientGroup.mk_surjective (v.val.hom c)
  rw [traceProbe, ha, ← hb, ← show proj C = v.val.hom c from hC, trace_product, test_proj]
  simp only [Holonomy.quad]
  ring

theorem probe_ratio (j : Fin d₀) (q : X₀) :
    let Q := leftProbe F j
    let R := rightProbe F j
    let f c := traceProbe (cuff D j q) (D.axis j).deck Q.b c (Q.normalizedRep q)
    0 < f Q.b ∧ upperSquare Q R q = f R.b / f Q.b := by
  let Q := leftProbe F j
  let R := rightProbe F j
  let v := Q.normalizedRep q
  let l := cuff D j q
  have hl : 0 < l := (F.chart q).property j |>.trans_eq (chart_length F q j)
  obtain ⟨A, _, ht, h⟩ := (Liftable.const (x := (0 : ℝ)) (v.val.hom Q.b)).positive (Q.second v)
  have hh : proj (A 0) = v.val.hom Q.b := h.self_of_nhds
  have ha : v.val.hom (D.axis j).deck = proj (mD l) := normalized_waist F j q
  have hn := normalized_lower v l (A 0) hl ha hh ht.le (by
    rw [← (probes_around F j).1.2.1]
    exact Q.independent _)
  have h₁ : Holonomy.test up (v.val.hom Q.b) = 1 := left_unit Q q
  have hp := mul_pos (trace_factor_pos (Real.one_lt_exp_iff.mpr hl)) (sq_pos_of_ne_zero hn)
  change 0 < traceProbe l (D.axis j).deck Q.b Q.b v ∧
    Holonomy.test up (v.val.hom R.b) =
      traceProbe l (D.axis j).deck Q.b R.b v / traceProbe l (D.axis j).deck Q.b Q.b v
  rw [probe_product l v ha hh, probe_product l v ha hh R.b, h₁, mul_one]
  exact ⟨hp, (mul_div_cancel_left₀ _ hp.ne').symm⟩

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
