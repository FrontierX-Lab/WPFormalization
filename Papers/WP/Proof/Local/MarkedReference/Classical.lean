import Papers.WP.Proof.Local.CoreEndsDictionary.ReferenceLabels
import Papers.WP.Proof.Local.WeilPetersson.ReferencePants
import Papers.WP.Proof.Local.MarkedReference.ActualCommonGermQuotients
import Papers.WP.Proof.Local.MarkedReference.ActualFixedMarkingFromEndGerm
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! One independently classical labelled finite-type marking theorem.
It concerns arbitrary ACTUAL finite geodesic cuts and fixed cofinite references,
not word supports, tuples, WP integration, statistical estimates or limits.
The source-by-condition derivation is recorded in EXTERNAL_ASSUMPTIONS.md. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.MarkedReference.Classical
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CoreMarking WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Topology WP.V5.Stage1.CoherentLift PhysicalCuspLabels
open WP.V5.Spectral.ActualCuspCountProof

/-- Derived ordinary finite-type/oriented-covering specialization. The fixed
reference's pants topology fixes the REAL genus. Target ends comprise its
actual cusps and its distinct actual formal boundary circles; the complete
target quotient may have infinite-area funnels. All actions are literal.
The conclusion includes a plane isotopy, not an ideal-circle conjugacy.

Sources: Farb–Margalit Thm1.1/1.12, actual finite-cut/core/end classification
in the frozen Nielsen dossier, Hatcher Prop1.33/1.34 and Cor4.25. The
reference is ALREADY cofinite; no hyperbolic realization is inferred solely
from topology. Proof and exact condition mapping are in the source dossier. -/
theorem fixed_reference_marking
    (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (hf : OrbitSurface.area Delta univ ≠ ⊤)
    (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : ℍ) (hz : z ∈ FiniteCut.cutOpen Delta F)
    (hgroup : pieceGroup Delta F z=l.group)
    (hdomain : pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group)
    {a k g : ℕ} (Q : PeripheralSystem Gamma a) (bd : BoundarySystem Gamma k)
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val (a+k))
    (pants : ReferencePants R P g)
    (hg : OriginalBD.geometricGenus Delta F z hz hf hs hd=g) :
    Nonempty (CoreMarking R Gamma P Q bd) := by
  let r := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology r.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul r.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let hR := actual_reference_native_finite_area R r
  let A := corePairData r.group hR
  have hGenus : A.genus = g := actual_reference_geometricGenus R r hR P pants
  have hCusps : cuspNumber r.group = a+k := actual_cuspClass_card R.val r P
  have hP : Nonempty (StandardOrientable.PairModel (deepParabolicTruncation r.group A.depth)
      (coreBoundary r.group A.depth) g (a+k)) := by
    have h : Nonempty (StandardOrientable.PairModel (deepParabolicTruncation r.group A.depth)
        (coreBoundary r.group A.depth) A.genus (cuspNumber r.group)) := ⟨A.pair⟩
    simpa only [hGenus,hCusps] using h
  obtain ⟨p⟩ := hP
  have hv : 1 ≤ g ∨ 1 ≤ a+k := by
    have h := geometric_stability r.group hR
    change 2 < 2 * A.genus + cuspNumber r.group at h
    rw [hGenus,hCusps] at h
    omega
  let K := finiteCutCompactCore Delta F z hz
  let M := markedCoreBoundary Delta F hs hd z hz hf
  let b := OriginalBD.borderedGeometry Delta F z hz hf hs hd
  let j := actualTargetEndLabels Delta F z Gamma l hgroup hdomain Q bd
  obtain ⟨Bfree,m,B,hFree,_,hm,_⟩ := OriginalBD.borderedGeometry_genus_semantics Delta F z hz hf hs hd
  let := finite_cut_boundary_components Delta F hs hd z hz
  let := finite_finiteCutCuspClasses Delta F z hz hf
  have hI : Nat.card (markedIndex Delta F z) =
      Nat.card (ConnectedComponents (boundary (pieceGroup Delta F z) (pieceDomain Delta F z))) +
        Nat.card (ParabolicCuspClass (pieceGroup Delta F z)) := Nat.card_sum
  have hM : m = a + k := hm.trans (hI.symm.trans ((Nat.card_congr j.symm).trans (Nat.card_fin _)))
  have hG : b.genus = g := hg
  have hQ : Nonempty (StandardOrientable.PairModel K M g (a+k)) := by
    have hV : Nonempty (StandardOrientable.PairModel K Bfree b.genus m) := ⟨B⟩
    simpa only [hFree,hM,hG] using hV
  obtain ⟨q⟩ := hQ
  have hSmall : A.depth < 1 / 4 := A.small.trans (by norm_num)
  obtain ⟨ε,H,x,hx,hEnds⟩ := actual_matching_quotients_with_common_germ r.group p hv
    Delta F hs hd z hz hf hR A.positive hSmall q
  exact actual_fixed_marking_of_end_germ Gamma l Delta F hs hd z hz hgroup hdomain
    Q bd R r P A.depth A.positive hSmall ε H x hx hEnds

end WP.V5.Local.MarkedReference.Classical
