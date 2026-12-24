import Papers.WP.Proof.Local.PreassignedCut.NormalZero
import Papers.WP.Proof.Local.SourceSlotRealization.Physical

/-! The original source p_K record, not an existential replacement record.
All-edge incidence is proved by the ORIGINAL source-pattern isomorphism;
individual side flips and the two formal sides of every loop are retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.PreassignedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.WordLines WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor
open WP.V5.ActualCutFibres WP.Critical WP.V5.Stage1.RootedClasses WP.V5.SourceSlotRealization
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  {k g n : ℕ} (p : SlotPattern k) (h : Fin (Fintype.card (Vertex p))→ℕ)
  (o : RootedOrbits T (skeleton p) {root p} h (g:=g) (n:=n))
  (X : G.Moduli g n (fun _=>0)) (kappa : Fin (Fintype.card p.Edge)→H.Primitive g n X)
  (hkappa : T.orbitMem o.val X kappa) (C : CutComponentRealization A T o.val X kappa hkappa)
local notation "c" => rootVertex (skeleton p) {root p} h o (root p)
include AC

/-- For EVERY preassigned original p_K record and EVERY normal actual
realization, an edge longer than the source tuple budget makes the SAME root
NN fibre zero and the signed integrand identically zero (hence integrable).
The source positive-order convention is explicit. No genus/area budget,
new physical box, same-image condition, alternate record, desired fibre
identification or paper estimate occurs as an input. -/
theorem source_pattern_fibres_zero_outside_box
    (CD : IntrinsicRegionData (A.model g n X) (C.piece c))
    (hB : DeckRegularity (A.model g n X).surface)
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (aC : PSL2) (hpC : ∀v∈(C.piece c).model.surface.domain,
      (C.piece c).point ((C.piece c).model.surface.project v)=
        (A.model g n X).surface.project (aC • v))
    (Gamma : CoreGroup) (coreC : CoreCoordinateRealization (C.piece c).model.surface Gamma.val)
    (R0 : ℝ) (hR : 0≤R0) (j : ℕ) (_hj : 1≤j)
    (hbad : ∃e,4*R0*(2*(j:ℝ)+(2*(j:ℝ))^2)<H.length (kappa e)) :
    (∀f:(Fin j→PSL2)→ℝ≥0∞,Measurable f→actualFibre R0 j f Gamma=0) ∧
    (∀f:(Fin j→PSL2)→ℝ,
      (∀fr,signedFrameValue Gamma R0 j f fr=0) ∧
      Integrable (signedFrameValue Gamma R0 j f) (frameMeasure Gamma.val) ∧
      signedFibre Gamma R0 j f=0) :=
  preassigned_star_zero A T AC o.val X kappa hkappa C c CD (selected_actual_star T p h o)
    hB l aC hpC Gamma coreC R0 hR j hbad

/-- Exact source K_R^j bounded Borel test is read through its ORIGINAL zero
extension. The stronger pointwise zero above requires no artificial bound
on f and supplies absolute integrability rather than a default Bochner value. -/
theorem source_pattern_window_signed_zero
    (CD : IntrinsicRegionData (A.model g n X) (C.piece c))
    (hB : DeckRegularity (A.model g n X).surface)
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (aC : PSL2) (hpC : ∀v∈(C.piece c).model.surface.domain,
      (C.piece c).point ((C.piece c).model.surface.project v)=
        (A.model g n X).surface.project (aC • v))
    (Gamma : CoreGroup) (coreC : CoreCoordinateRealization (C.piece c).model.surface Gamma.val)
    (R0 : ℝ) (hR : 0≤R0) (j : ℕ) (hj : 1≤j)
    (hbad : ∃e,4*R0*(2*(j:ℝ)+(2*(j:ℝ))^2)<H.length (kappa e))
    (f : WP.V5.Local.TupleIntegral.WindowTuple R0 j→ℝ) :
    Integrable (signedFrameValue Gamma R0 j (WP.V5.Local.TupleIntegral.extendWindowTest f))
      (frameMeasure Gamma.val) ∧
    signedFibre Gamma R0 j (WP.V5.Local.TupleIntegral.extendWindowTest f)=0 :=
  (source_pattern_fibres_zero_outside_box A T AC p h o X kappa hkappa C CD hB l aC hpC
    Gamma coreC R0 hR j hj hbad).2 (WP.V5.Local.TupleIntegral.extendWindowTest f) |>.2


/-- The same cutoff in the ORIGINAL labelled physical boundary vector
x_p(y), including BOTH slots of every self-pair. No relabelled/alternate
record or cancellation of loop multiplicities enters this specialization. -/
theorem source_pattern_slot_fibres_zero
    (CD : IntrinsicRegionData (A.model g n X) (C.piece c))
    (hB : DeckRegularity (A.model g n X).surface)
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (aC : PSL2) (hpC : ∀v∈(C.piece c).model.surface.domain,
      (C.piece c).point ((C.piece c).model.surface.project v)=
        (A.model g n X).surface.project (aC • v))
    (Gamma : CoreGroup) (coreC : CoreCoordinateRealization (C.piece c).model.surface Gamma.val)
    (R0 : ℝ) (hR : 0≤R0) (j : ℕ) (hj : 1≤j)
    (hbad : ∃i:Fin k,4*R0*(2*(j:ℝ)+(2*(j:ℝ))^2)<
      p.slotLengths (fun e=>H.length (kappa (edgeLab p e))) i) :
    (∀f:(Fin j→PSL2)→ℝ≥0∞,Measurable f→actualFibre R0 j f Gamma=0) ∧
    (∀f:(Fin j→PSL2)→ℝ,
      (∀fr,signedFrameValue Gamma R0 j f fr=0) ∧
      Integrable (signedFrameValue Gamma R0 j f) (frameMeasure Gamma.val) ∧
      signedFibre Gamma R0 j f=0) := by
  apply source_pattern_fibres_zero_outside_box A T AC p h o X kappa hkappa C CD hB l
    aC hpC Gamma coreC R0 hR j hj
  obtain ⟨i,hi⟩:=hbad
  let q:=physicalSlots A T p h o X kappa hkappa C i
  have he:=WP.V5.Stage1.ActualRecording.actual_slot_physical_length A T o.val X kappa hkappa C c q
  have hs:=physical_slot_length A T p h o X kappa hkappa C i
  change (C.piece c).model.curves.length ((C.piece c).boundary.curve q)=_ at hs
  rw [hs] at he
  exact ⟨(C.halfSideEquiv c q).val.1,he ▸ hi⟩

end WP.V5.PreassignedCut
