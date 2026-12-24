import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositivePhysicalDisintegration

/-! Restricted positive Fenchel–Nielsen disintegration.
These arguments adapt the chart and twist reductions in ActualPositiveQuotientMass,
ActualPositiveMeasuredFibre and ActualPositivePhysicalDisintegration to an arbitrary
measurable function of all the unmarked child surfaces. The quotient formula used
below is the original physical-period product formula. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped MatrixGroups ENNReal BigOperators UpperHalfPlane

namespace WP.V5.GenuineChildCut.TightFibre

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Local.Joint

universe u v w
variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W₀ : ClassicalWPSource B) (J : ClassicalBorderedSlices W₀)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
  (x : PositiveLengths r)
  {W : ∀ c, Set (Fin (D.boundaryCount c))}
  (b : ∀ c, LengthFace (D.boundaryCount c) (W c))

local notation "S" c:max => W₀.typeData (D.genus c) (D.boundaryCount c) (st c)
local notation "F" c:max => J.typeSource (D.genus c) (D.boundaryCount c) (st c)
local notation "L" c:max => b c
local notation "P" c:max => pieceReference W₀ D st c
local notation "K" c:max => MappingClass (P c) (S c).markingGroup
local notation "Y" c:max => BorderedWP.MarkedClass (P c) (L c).val
local notation "C" c:max =>
  ((F c).family.coordinates (L c).val (L c).nonnegative).chart.toMeasurableEquiv
local notation "μ" c:max =>
  BorderedWP.markedFNMeasure ((F c).family.coordinates (L c).val (L c).nonnegative)
local notation "ν" c:max => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)
local notation "T" => Fin r → ℝ
local notation "Z" => CutFNPositiveChildren D


set_option maxHeartbeats 1500000 in
-- The integral is over the dependent product of all original orbifold quotient charts.
/-- The actual fixed physical fibre in positive child coordinates is
the original full-orbifold product with the actual real period factor. -/
theorem coordinate_integral
    {Γ : Type*} [Group Γ] [Countable Γ] [MulAction Γ (T × (∀ c, Y c))]
    (e : (∀ c, K c) × (Fin r → ℤ) ≃ Γ)
    (shift : (∀ c, K c) → (∀ c, Y c) → T)
    (hAct :
      let _ (c : Fin D.components) : MulAction (K c) (Y c) :=
        ((F c).family.action (L c).val (L c).nonnegative).action
      ∀ h m t y, e (h,m) • (t,y) = (shift h y + physicalTwistPeriodVector x m + t,h • y))
    (weight : T × Z → ℝ≥0∞) (hw : Measurable weight)
    (hWeight : ∀ p : T × (∀ c, Y c), (∑' k : Γ,
      weight ((k • p).1,fun c => (C c) ((k • p).2 c))) = 1)
    (test : (∀ c, G.Moduli (D.genus c) (D.boundaryCount c) (L c).val) → ℝ≥0∞)
    (hTest : Measurable test) :
    (∫⁻ p : T × Z, test (fun c => (F c).originalChildQuotient (L c).val (L c).nonnegative
      ((C c).symm (p.2 c))) * weight p ∂volume.prod (Measure.pi fun c => ν c)) =
      (∫⁻ y, test y ∂Measure.pi fun c =>
        G.wpMeasure (D.genus c) (D.boundaryCount c) (L c).val) *
        ∏ i, ENNReal.ofReal (x.val i) := by
  let E := MeasurableEquiv.piCongrRight (fun c : Fin D.components => C c)
  let p := MeasurableEquiv.prodCongr (MeasurableEquiv.refl T) E
  let _ (c : Fin D.components) : SigmaFinite (ν c) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
      rw [positiveCoordinateMeasure_map]; infer_instance)
  let _ (c : Fin D.components) : SigmaFinite (μ c) :=
    (C c).symm.measurableEmbedding.sigmaFinite_map
  have hC (c : Fin D.components) : MeasurePreserving (C c) (μ c) (ν c) := by
    refine ⟨(C c).measurable,?_⟩
    change ((ν c).map (C c).symm).map (C c) = _
    rw [Measure.map_map (C c).measurable (C c).symm.measurable,
      show (C c : Y c → _) ∘ (C c).symm = id from funext (C c).apply_symm_apply,Measure.map_id]
  have hE : MeasurePreserving E (Measure.pi fun c => μ c) (Measure.pi fun c => ν c) :=
    measurePreserving_pi (fun c => μ c) (fun c => ν c) hC
  have hp : MeasurePreserving p (volume.prod (Measure.pi fun c => μ c))
      (volume.prod (Measure.pi fun c => ν c)) := by
    refine ⟨p.measurable,?_⟩
    change (volume.prod (Measure.pi fun c => μ c)).map (Prod.map id E) = _
    rw [←Measure.map_prod_map _ _ measurable_id E.measurable,Measure.map_id,hE.map_eq]
  let w := weight ∘ p
  have hw' : Measurable w := hw.comp p.measurable
  let view (z : T × Z) (c : Fin D.components) :=
    (F c).originalChildQuotient (L c).val (L c).nonnegative ((C c).symm (z.2 c))
  have hView : Measurable view := measurable_pi_iff.mpr fun c =>
    ((F c).measurable_originalChildQuotient (L c).val (L c).nonnegative).comp
      ((C c).symm.measurable.comp ((measurable_pi_apply c).comp measurable_snd))
  have he (z : T × (∀ c, Y c)) : view (p z) = fun c =>
      (F c).originalChildQuotient (L c).val (L c).nonnegative (z.2 c) := by
    funext c
    change (F c).originalChildQuotient _ _ ((C c).symm ((C c) (z.2 c))) = _
    rw [(C c).symm_apply_apply]
  change (∫⁻ z, test (view z) * weight z ∂volume.prod (Measure.pi fun c => ν c)) = _
  rw [←hp.lintegral_comp (show Measurable (fun z => test (view z) * weight z) from
    (hTest.comp hView).mul hw)]
  simp_rw [he]
  exact lintegral_positive_child_product_with_physical_periods W₀ J D st x b
    e shift hAct w hw' hWeight test hTest

end WP.V5.GenuineChildCut.TightFibre

namespace WP.V5.GenuineChildCut.TightFibre

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Local.Joint

universe u v w
variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W₀ : ClassicalWPSource B) (J : ClassicalBorderedSlices W₀)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
  (x : PositiveLengths r)
  {W : ∀ c, Set (Fin (D.boundaryCount c))}
  (b : ∀ c, LengthFace (D.boundaryCount c) (W c))

local notation "S" c:max => W₀.typeData (D.genus c) (D.boundaryCount c) (st c)
local notation "F" c:max => J.typeSource (D.genus c) (D.boundaryCount c) (st c)
local notation "L" c:max => b c
local notation "P" c:max => pieceReference W₀ D st c
local notation "K" c:max => MappingClass (P c) (S c).markingGroup
local notation "Y" c:max => BorderedWP.MarkedClass (P c) (L c).val
local notation "C" c:max =>
  ((F c).family.coordinates (L c).val (L c).nonnegative).chart.toMeasurableEquiv
local notation "T" => Fin r → ℝ
local notation "Z" => CutFNPositiveChildren D
local notation "Yprod" => ∀ c : Fin D.components,
  BorderedWP.MarkedClass (pieceReference W₀ D st c) (b c).val
local notation "ν" =>
  Measure.pi (fun c : Fin D.components =>
    positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))


variable {M : Type*} [MeasurableSpace M] {Γ : Type*} [Group Γ] [Countable Γ] [MulAction Γ M]

private def readPositiveChildFibre
    (e : M ≃ᵐ PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D)) (p : M) :
    (Fin r → ℝ) × Yprod :=
  ((e p).2.1,fun c : Fin D.components => (C c).symm ((e p).2.2 c))

private def placePositiveChildFibre
    (e : M ≃ᵐ PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D))
    (t : Fin r → ℝ) (y : Yprod) : M :=
  e.symm (x,(t,fun c : Fin D.components => (C c) (y c)))

local notation "read" e:max p:max => readPositiveChildFibre W₀ J D st b e p
local notation "place" e:max t:max y:max => placePositiveChildFibre W₀ J D st x b e t y

set_option maxHeartbeats 1500000 in
-- The integral is over the dependent product of all original orbifold quotient charts.
/-- An actual invariant-length chart, with the literal original child
restriction and physical period action, has the original product
orbifold fibre integral for every marked unfolding partition. -/
theorem chart_integral
    (F₀ : M ≃ᵐ PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D))
    (φ : Γ →* (∀ c : Fin D.components, K c)) (hφ : Surjective φ)
    (hBase : ∀ (k : Γ) p, (F₀ (k • p)).1 = (F₀ p).1)
    (hChild :
      let _ (c : Fin D.components) : MulAction (K c) (Y c) :=
        ((F c).family.action (L c).val (L c).nonnegative).action
      ∀ (k : Γ) (t : T) (y : Yprod), (read F₀ (k • place F₀ t y)).2 = φ k • y)
    (hTwist : ∀ (k : Γ) (t : T) (y : Yprod) (i : Fin r) (s : ℝ),
      (read F₀ (k • place F₀ ((Pi.single i s : T)+t) y)).1 =
        (Pi.single i s : T)+(read F₀ (k • place F₀ t y)).1)
    (hPeriod : ∀ m : Fin r → ℤ, ∃ k : Γ, φ k = 1 ∧
      ∀ (t : T) (y : Yprod), (read F₀ (k • place F₀ t y)).1 = physicalTwistPeriodVector x m+t)
    (hKernel : ∀ k : Γ, φ k = 1 → ∃ m : Fin r → ℤ, ∀ b : Γ, φ b = 1 →
      (∀ (t : T) (y : Yprod), (read F₀ (b • place F₀ t y)).1 =
        physicalTwistPeriodVector x m+t) → k = b)
    (weight : M → ℝ≥0∞) (hw : Measurable weight)
    (hWeight : ∀ p : M, (∑' k : Γ, weight (k • p)) = 1)
    (test : (∀ c, G.Moduli (D.genus c) (D.boundaryCount c) (L c).val) → ℝ≥0∞)
    (hTest : Measurable test) :
    (∫⁻ z : T × Z, test (fun c => (F c).originalChildQuotient (L c).val (L c).nonnegative
      ((C c).symm (z.2 c))) * weight (F₀.symm (x,z)) ∂volume.prod ν) =
      (∫⁻ y, test y ∂Measure.pi fun c =>
        G.wpMeasure (D.genus c) (D.boundaryCount c) (L c).val) *
        ∏ i, ENNReal.ofReal (x.val i) := by
  let _ (c : Fin D.components) : MulAction (K c) (Y c) :=
    ((F c).family.action (L c).val (L c).nonnegative).action
  let encode (p : M) : T × Yprod := read F₀ p
  let decode (p : T × Yprod) : M := place F₀ p.1 p.2
  have hEncDec (p : T × Yprod) : encode (decode p) = p := by
    suffices F₀ (decode p) = (x,(p.1,fun c : Fin D.components => (C c) (p.2 c))) from by
      change ((F₀ (decode p)).2.1,fun c => (C c).symm ((F₀ (decode p)).2.2 c)) = p
      rw [this]
      exact Prod.ext rfl (funext fun c => (C c).symm_apply_apply _)
    exact F₀.apply_symm_apply _
  have hDecEnc (p : M) (h : (F₀ p).1 = x) : decode (encode p) = p := by
    apply F₀.injective
    change F₀ (F₀.symm (x,((F₀ p).2.1,
      fun c : Fin D.components => (C c) ((C c).symm ((F₀ p).2.2 c))))) = _
    rw [F₀.apply_symm_apply]
    exact Prod.ext h.symm (Prod.ext rfl (funext fun c => (C c).apply_symm_apply _))
  have hDecodeBase (p : T × Yprod) : (F₀ (decode p)).1 = x :=
    congrArg Prod.fst (F₀.apply_symm_apply _)
  let _ : MulAction Γ (T × Yprod) :=
    { smul := fun k p => encode (k • decode p)
      one_smul p := by
        change encode ((1 : Γ) • decode p) = p
        rw [one_smul,hEncDec]
      mul_smul k g p := by
        change encode ((k*g) • decode p) = encode (k • decode (encode (g • decode p)))
        rw [hDecEnc _ ((hBase g (decode p)).trans (hDecodeBase p)),mul_smul] }
  have hChild' (k : Γ) (t : T) (y : Yprod) : (k • (t,y)).2 = φ k • y := hChild k t y
  have hTwist' (k : Γ) (t s : T) (y : Yprod) :
      k • (s+t,y) = (s+(k • (t,y)).1,(k • (t,y)).2) := by
    apply Prod.ext
    · classical
      let v (I : Finset (Fin r)) : T := ∑ i ∈ I, Pi.single i (s i)
      have hComm (I : Finset (Fin r)) : (k • (v I+t,y)).1 = v I+(k • (t,y)).1 := by
        induction I using Finset.induction_on with
        | empty => simp [v]
        | @insert i I hi hI =>
          have hV : v (insert i I) = Pi.single i (s i)+v I := by simp [v,Finset.sum_insert hi]
          rw [hV,add_assoc]
          have hOne : (k • (Pi.single i (s i)+(v I+t),y)).1 =
              Pi.single i (s i)+(k • (v I+t,y)).1 := hTwist k (v I+t) y i (s i)
          rw [hOne,hI,add_assoc]
      have hAll : v Finset.univ = s := by
        funext i
        simp [v,Finset.sum_apply,Pi.single_apply]
      simpa only [hAll] using hComm Finset.univ
    · exact (hChild k (s+t) y).trans (hChild k t y).symm
  have hPeriod' (m : Fin r → ℤ) : ∃ k : Γ, φ k = 1 ∧
      ∀ (t : T) (y : Yprod), k • (t,y) = (physicalTwistPeriodVector x m+t,y) := by
    obtain ⟨k,hk,hA⟩ := hPeriod m
    refine ⟨k,hk,fun t y => Prod.ext (hA t y) ?_⟩
    rw [hChild',hk,one_smul]
  have hKernel' (k : Γ) (hk : φ k = 1) : ∃ m : Fin r → ℤ, ∀ b : Γ, φ b = 1 →
      (∀ (t : T) (y : Yprod), b • (t,y) = (physicalTwistPeriodVector x m+t,y)) → k = b := by
    obtain ⟨m,hA⟩ := hKernel k hk
    exact ⟨m,fun b hb hB => hA b hb (fun t y => congrArg Prod.fst (hB t y))⟩
  let _ : Nonempty Yprod := ⟨fun c => (C c).symm ⟨(fun _ => 1,fun _ => 0),fun _ => by norm_num⟩⟩
  obtain ⟨e,s,hs⟩ := exists_physical_twist_orbit_splitting x φ hφ hChild' hTwist' hPeriod' hKernel'
  let w (p : T × Z) := weight (F₀.symm (x,p))
  have hW : Measurable w :=
    hw.comp (F₀.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hNormalized (p : T × Yprod) : (∑' k : Γ,
      w ((k • p).1,fun c => (C c) ((k • p).2 c))) = 1 := by
    have hPoint (k : Γ) : w ((k • p).1,fun c => (C c) ((k • p).2 c)) = weight (k • decode p) := by
      change weight (decode (encode (k • decode p))) = _
      rw [hDecEnc _ ((hBase k (decode p)).trans (hDecodeBase p))]
    simpa only [hPoint] using hWeight (decode p)
  exact coordinate_integral W₀ J D st x b e s hs w hW hNormalized test hTest

end WP.V5.GenuineChildCut.TightFibre

namespace WP.V5.GenuineChildCut.TightFibre

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.BoundaryRelabelProposal

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
  {g n r : ℕ} (D : MulticurveCutData n r) (stable : ∀ c, Stable (D.genus c) (D.boundaryCount c))
  {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n} (E : ReferencePants R P g)
  {a : Fin n → ℝ} (C : MeasurablePhysicalFNCoordinates E a)
  (Aut : GeometricMarkingGroup P) [Countable (MappingClass P Aut)]
  (B : BorderedWP.InversePrecompositionAction P a Aut)
  (j : Fin r ↪ Fin (pantsDimension g n))
  (F₀ : BorderedWP.MarkedClass P a ≃ᵐ PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D))
  (x : PositiveLengths r) {Wz : ∀ c, Set (Fin (D.boundaryCount c))}
  (β : ∀ c, LengthFace (D.boundaryCount c) (Wz c))

local notation "T" => referenceOrderedOrientedStabilizer Aut (fun i => E.axis (j i))
local notation "M" => BorderedWP.MarkedClass P a
local notation "Y" => CutFNPositiveChildren D
local notation "V" => Fin r → ℝ
local notation "ν" => Measure.pi (fun c : Fin D.components =>
  positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))
local notation "src" => C.chart
local notation "mark" ρ:max => BorderedWP.toMarkedClass ρ
local notation "P[" c "]" => pieceReference W D stable c
local notation "F[" c "]" => (Slices.typeSource _ _ (stable c)).family
local notation "L[" c "]" => β c
local notation "childGrp" c:max => MappingClass (P[c]) (W.typeData _ _ (stable c)).markingGroup
local notation "child" c:max => BorderedWP.MarkedClass (P[c]) (L[c]).val
local notation "chart" c:max => ((F[c]).coordinates (L[c]).val (L[c]).nonnegative).chart
local notation "act" c:max => (F[c]).action (L[c]).val (L[c]).nonnegative
local notation "read" p:max c:max => (chart c).symm ((F₀ p).2.2 c)
private def placePositiveCutFibre (t : V) (y : ∀ c : Fin D.components, child c) : M :=
  F₀.symm (x,(t,fun c : Fin D.components => (chart c) (y c)))

local notation "orig" t:max y:max => placePositiveCutFibre W Slices D stable F₀ x β t y
local notation "moved" k:max ρ:max =>
  (C.chart (BorderedWP.move P _ B ((k).val.val) (mark ρ))).val
local notation "period" m:max ρ:max => ((C.chart (mark ρ)).val.1,fun d =>
  (C.chart (mark ρ)).val.2 d +
    ∑ i : Fin r, if j i = d then (m i : ℝ)*(C.chart (mark ρ)).val.1 (j i) else 0)

set_option maxHeartbeats 1600000 in
-- The action and product chart expand several dependent reindexings of the original cuts.
/-- The original fixed-length cut fibre has the full original child
orbifold measure with the actual physical twist-period factor. -/
theorem adapted_integral
    (φ : T →* (∀ c : Fin D.components, childGrp c)) (hφ : Surjective φ)
    (hLength : ∀ p i, (F₀ p).1.val i = (src p).val.1 (j i))
    (hTwists : ∀ p i, (F₀ p).2.1 i = (src p).val.2 (j i))
    (hRetained : ∀ p i t,
      (F₀ ((src).symm (borderedFNTwistCoordinate (j i) p t))).2.2 =
        (F₀ ((src).symm p)).2.2)
    (hPeriod : ∀ m : Fin r → ℤ, ∃ k : T, φ k = 1 ∧
      ∀ ρ : BorderedWP.MarkedRepresentation P a, moved k ρ = period m ρ)
    (hKernel : ∀ k : T, φ k = 1 → ∃ m : Fin r → ℤ,
      (∀ ρ : BorderedWP.MarkedRepresentation P a, moved k ρ = period m ρ) ∧
      ∀ b : T, φ b = 1 → ∀ ρ : BorderedWP.MarkedRepresentation P a,
        moved b ρ = period m ρ → k = b)
    (hChild : ∀ (k : T) (t : V) (y : ∀ c : Fin D.components, child c)
        (c : Fin D.components), read (BorderedWP.move P _ B k.val.val (orig t y)) c =
      BorderedWP.move (P[c]) _ (act c) (φ k c) (y c))
    (weight : M → ℝ≥0∞) (hw : Measurable weight)
    (hWeight : ∀ p : M, (∑' k : T, weight (BorderedWP.move P _ B k.val.val p)) = 1)
    (test : (∀ c, G.Moduli (D.genus c) (D.boundaryCount c) (L[c]).val) → ℝ≥0∞)
    (hTest : Measurable test) :
    (∫⁻ z : V × Y, test (fun c => (Slices.typeSource _ _ (stable c)).originalChildQuotient
      (L[c]).val (L[c]).nonnegative ((chart c).symm (z.2 c))) *
      weight (F₀.symm (x,z)) ∂volume.prod ν) =
      (∫⁻ y, test y ∂Measure.pi fun c =>
        G.wpMeasure (D.genus c) (D.boundaryCount c) (L[c]).val) *
        ∏ i, ENNReal.ofReal (x.val i) := by
  let _ := B.action
  let _ (c : Fin D.components) : MulAction (childGrp c) (child c) := (act c).action
  let _ : MulAction T M := MulAction.compHom M
    ((referenceOrderedTupleStabilizer Aut (fun i => (E.axis (j i)).deck)).subtype.comp
      (referenceOrderedOrientedStabilizer Aut (fun i => E.axis (j i))).subtype)
  have hBase (k : T) (p : M) : (F₀ (k • p)).1 = (F₀ p).1 := by
    apply Subtype.ext
    funext i
    rw [hLength,hLength]
    obtain ⟨f,hf,hW⟩ := exists_original_oriented_cut_based_representative P Aut
      (fun u => E.axis (j u)) k⁻¹
    have hf' : mappingClassOf P Aut f⁻¹ = k.val.val := by
      rw [map_inv,hf]
      change (k.val.val⁻¹)⁻¹ = k.val.val
      exact inv_inv _
    obtain ⟨d,hd⟩ := hW i
    have h := positive_oriented_preserves_cuff_length E C Aut B (j i) f d hd p
    rw [hf'] at h
    exact h
  have hAt (t : V) (y : ∀ c : Fin D.components, child c) :
      F₀ (orig t y) = (x,(t,fun c : Fin D.components => (chart c) (y c))) := F₀.apply_symm_apply _
  have hScalar (k : T) (t : V) (y : ∀ c : Fin D.components, child c) (i : Fin r) (s : ℝ) :
      (F₀ (k • orig (Pi.single i s+t) y)).2.1 = Pi.single i s+(F₀ (k • orig t y)).2.1 := by
    let p := orig t y
    let z := (src).symm (borderedFNTwistCoordinate (j i) (src p) s)
    have hChart : F₀ z = ((F₀ p).1,(Pi.single i s+(F₀ p).2.1,(F₀ p).2.2)) := by
      have hz : src z = borderedFNTwistCoordinate (j i) (src p) s := C.chart.apply_symm_apply _
      apply Prod.ext
      · apply Subtype.ext
        funext k
        rw [hLength,hz,hLength]
        rfl
      apply Prod.ext
      · funext k
        change (F₀ z).2.1 k = (Pi.single i s : Fin r → ℝ) k+(F₀ p).2.1 k
        rw [hTwists,hz,hTwists]
        change (src p).val.2 (j k) + (if j k = j i then s else 0) = _
        by_cases h : k = i
        · subst k
          simp [add_comm]
        · simp [h,j.injective.ne h,Pi.single_eq_of_ne]
      have hh := hRetained (src p) i s
      rw [C.chart.symm_apply_apply] at hh
      exact hh
    have hz : z = orig (Pi.single i s+t) y := by
      apply F₀.injective
      rw [hAt]
      rw [hChart,hAt]
    rw [←hz]
    funext a
    change (F₀ (k • z)).2.1 a = (Pi.single i s : Fin r → ℝ) a+(F₀ (k • p)).2.1 a
    rw [hTwists,hTwists]
    obtain ⟨f,hf,hW⟩ := exists_original_oriented_cut_based_representative P Aut
      (fun u => E.axis (j u)) k⁻¹
    have hf' : mappingClassOf P Aut f⁻¹ = k.val.val := by
      rw [map_inv,hf]
      change (k.val.val⁻¹)⁻¹ = k.val.val
      exact inv_inv _
    obtain ⟨d,hd⟩ := hW i
    have hCov := positive_oriented_marking_commutes_physical_twist E C Aut B (j i) f d hd p s
    rw [hf'] at hCov
    change src (k • z) = borderedFNTwistCoordinate (j i) (src (k • p)) s at hCov
    rw [hCov]
    change (src (k • p)).val.2 (j a)+(if j a = j i then s else 0) = _
    by_cases h : a = i
    · subst a
      simp [add_comm]
    · simp [h,j.injective.ne h,Pi.single_eq_of_ne]
  have hShift (k : T) (m : Fin r → ℤ)
      (hm : ∀ ρ : BorderedWP.MarkedRepresentation P a, moved k ρ = period m ρ) (p : M) :
      (F₀ (k • p)).2.1 = physicalTwistPeriodVector (F₀ p).1 m+(F₀ p).2.1 := by
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep p
    have hr : mark ρ = p := hρ
    have hCore : (src (k • p)).val =
        ((src p).val.1,fun d => (src p).val.2 d +
          ∑ i : Fin r, if j i = d then (m i : ℝ)*(src p).val.1 (j i) else 0) := by
      change ((src) (BorderedWP.move P _ B k.val.val p)).val = _
      rw [←hr]
      change moved k ρ = period m ρ
      exact hm ρ
    exact original_measured_cut_chart_retained_period D (src) F₀ j hLength hTwists m p (k • p) hCore
  have hChild' (k : T) (t : V) (y : ∀ c : Fin D.components, child c) :
      (fun c : Fin D.components => read (k • orig t y) c) = φ k • y :=
    funext (hChild k t y)
  have hP (m : Fin r → ℤ) : ∃ k : T, φ k = 1 ∧
      ∀ t : V, ∀ y : ∀ c : Fin D.components, child c,
        (F₀ (k • orig t y)).2.1 = physicalTwistPeriodVector x m+t := by
    obtain ⟨k,hk,hm⟩ := hPeriod m
    refine ⟨k,hk,fun t y => ?_⟩
    rw [hShift k m hm,hAt]
  have hK (k : T) (hk : φ k = 1) : ∃ m : Fin r → ℤ, ∀ b : T, φ b = 1 →
      (∀ t : V, ∀ y : ∀ c : Fin D.components, child c,
        (F₀ (b • orig t y)).2.1 = physicalTwistPeriodVector x m+t) → k = b := by
    obtain ⟨m,hm,hUniq⟩ := hKernel k hk
    refine ⟨m,fun b hb hB => ?_⟩
    let y (c : Fin D.components) : child c :=
      (chart c).symm ⟨(fun _ => 1,fun _ => 0),fun _ => by norm_num⟩
    let p := orig 0 y
    have hSame : k • p = b • p := by
      apply F₀.injective
      refine Prod.ext ((hBase k p).trans (hBase b p).symm) (Prod.ext ?_ ?_)
      · rw [hShift k m hm]
        change physicalTwistPeriodVector (F₀ (orig 0 y)).1 m+(F₀ (orig 0 y)).2.1 = _
        rw [hAt]
        exact (hB 0 y).symm
      · funext c
        apply (chart c).symm.injective
        have hkChild := congrFun (hChild' k 0 y) c
        have hbChild := congrFun (hChild' b 0 y) c
        rw [hk,one_smul] at hkChild
        rw [hb,one_smul] at hbChild
        exact hkChild.trans hbChild.symm
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep p
    have hr : mark ρ = p := hρ
    have hAtρ : moved b ρ = moved k ρ := by
      have hs := congrArg (fun q : M => (src q).val) hSame
      change ((src) (BorderedWP.move P _ B k.val.val p)).val =
        ((src) (BorderedWP.move P _ B b.val.val p)).val at hs
      rw [←hr] at hs
      exact hs.symm
    exact hUniq b hb ρ (hAtρ.trans (hm ρ))
  exact chart_integral W Slices D stable x β F₀
    φ hφ hBase hChild' hScalar hP hK weight hw hWeight test hTest

end WP.V5.GenuineChildCut.TightFibre

namespace WP.V5.GenuineChildCut.TightFibre

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w

set_option maxHeartbeats 3500000 in
-- The parent and child charts, twist periods and relative kernels share dependent indices.
set_option maxRecDepth 6500 in
-- The inherited marking is represented by the complete adapted pants refinement.
theorem restricted_fibre
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
    {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc}
    (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
    {g n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (hg : Stable g n) (i₀ : Fin r)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components)
    (l : SL2Lift (Deck (W₀.typeData g n hg).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {Z₀ : Set (Fin n)} (L : LengthFace n Z₀) :
    let S := W₀.typeData g n hg
    let R := S.reference
    let P := S.referencePeripheral
    let Aut := S.markingGroup
    let B := (Slices.typeSource g n hg).family.action L.val L.nonnegative
    let K := fun t => W₀.typeData (D.genus t) (D.boundaryCount t) (st t)
    let Y := PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D)
    ∃ (E : ReferencePants R P g) (C : MeasurablePhysicalFNCoordinates E L.val)
      (kept : Fin r ↪ Fin (pantsDimension g n))
      (chart : BorderedWP.MarkedClass P L.val ≃ᵐ Y)
      (J : ∀ t : Fin D.components, Deck (K t).reference.val →* Deck R.val),
      let a := fun i => E.axis (kept i)
      let T := referenceOrderedOrientedStabilizer Aut a
      let X := BorderedWP.MarkedRepresentation P L.val
      let pt := fun ρ : X => BorderedWP.toMarkedClass ρ
      (let κ := (actualReferencePantsCut R l P E).classes ∘ kept
       let F := actualReferencePantsCut R l P E
       Nonempty ((cutData l.group κ (F.injective.comp kept.injective)
         (fun i => F.simple (kept i)) (fun i j h => F.disjoint (kept i) (kept j)
           (kept.injective.ne h))
         (actual_reference_native_finite_area R l)
         (peripheralCuspClassEquiv R.val l P)).Isomorphism D)) ∧
      MeasurePreserving chart (BorderedWP.markedFNMeasure
        ((Slices.typeSource g n hg).family.coordinates L.val L.nonnegative))
        (positiveLengthMeasure.prod (volume.prod
          (Measure.pi fun c => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)))) ∧
      (∀ p i, (chart p).1.val i = (C.chart p).val.1 (kept i)) ∧
      (∀ (ρ : X) (t : Fin D.components),
        let A := inheritedCutLengths D t L.val (chart (pt ρ)).1.val
        ∃ (hA : ∀ j, 0 ≤ A j) (σ : BorderedWP.MarkedRepresentation (K t).referencePeripheral A),
          σ.val = restrictMarkedHolonomy (J t) ρ.val ∧
          ((Slices.typeSource _ _ (st t)).family.coordinates A hA).chart
            (BorderedWP.toMarkedClass σ) = (chart (pt ρ)).2.2 t) ∧
      ∀ (w : BorderedWP.MarkedClass P L.val → ℝ≥0∞), Measurable w →
        (∀ p, (∑' k : T, w (BorderedWP.move P _ B k.val.val p)) = 1) →
        ∀ x : PositiveLengths r,
        let lengths := fun c => inheritedCutLengths D c L.val x.val
        ∀ hNN : ∀ c i, 0 ≤ lengths c i,
        ∀ test : (∀ c, G.Moduli (D.genus c) (D.boundaryCount c) (lengths c)) → ℝ≥0∞,
        Measurable test →
        (∫⁻ z : (Fin r → ℝ) × CutFNPositiveChildren D,
          test (fun c => (Slices.typeSource _ _ (st c)).originalChildQuotient
            (lengths c) (hNN c)
            (((Slices.typeSource _ _ (st c)).family.coordinates _ (hNN c)).chart.symm
              (z.2 c))) * w (chart.symm (x,z))
          ∂volume.prod (Measure.pi fun c => positiveCoordinateMeasure
            (D.genus c) (D.boundaryCount c))) =
          (∫⁻ y, test y ∂Measure.pi fun c => G.wpMeasure (D.genus c) (D.boundaryCount c)
            (lengths c)) * ∏ i, ENNReal.ofReal (x.val i) := by
  classical
  let S := W₀.typeData g n hg
  let R := S.reference
  let P := S.referencePeripheral
  let Aut := S.markingGroup
  let B := (Slices.typeSource g n hg).family.action L.val L.nonnegative
  let _ : Countable (MappingClass P Aut) := S.sourceMarkingGroup_countable
  obtain ⟨E,C,j,F,J,φ,hφ,hPeriod,hKernel,hCut,hMeasure,hLength,hTwist,hKeep,hRep,hMove⟩ :=
    exists_positive_measured_children_with_restriction W₀ Slices D st hg i₀ hConn hEuler l L
  let a (i : Fin r) := E.axis (j i)
  let T := referenceOrderedOrientedStabilizer Aut a
  have hBase (k : T) (p : BorderedWP.MarkedClass P L.val) :
      (F (BorderedWP.move P _ B k.val.val p)).1 = (F p).1 := by
    apply Subtype.ext
    funext i
    rw [hLength,hLength]
    obtain ⟨f,hf,hW⟩ := exists_original_oriented_cut_based_representative P Aut a k⁻¹
    have hf' : mappingClassOf P Aut f⁻¹ = k.val.val := by
      rw [map_inv,hf]
      change (k.val.val⁻¹)⁻¹ = k.val.val
      exact inv_inv _
    obtain ⟨d,hd⟩ := hW i
    rw [←hf']
    exact positive_oriented_preserves_cuff_length E C Aut B (j i) f d hd p
  refine ⟨E,C,j,F,J,hCut,hMeasure,hLength,hRep,?_⟩
  intro w hw hwNorm x lengths hNN test hTest
  let Z (c : Fin D.components) := {u | inheritedCutLengths D c L.val x.val u = 0}
  have hN (c : Fin D.components) (u : Fin (D.boundaryCount c)) :
      0 ≤ inheritedCutLengths D c L.val x.val u := by
    unfold inheritedCutLengths
    cases (Fintype.equivFin (D.Boundary c)).symm u with
    | inl z => exact L.nonnegative z.val
    | inr z => exact (x.property z.val.1).le
  let b (c : Fin D.components) : LengthFace (D.boundaryCount c) (Z c) :=
    ⟨inheritedCutLengths D c L.val x.val,fun u =>
      ⟨fun h => h,fun h => lt_of_le_of_ne (hN c u) (Ne.symm h)⟩⟩
  refine adapted_integral W₀ Slices D st E C Aut B j F x b
    φ hφ hLength hTwist hKeep hPeriod hKernel ?_ w hw hwNorm test hTest
  intro k t y c
  let H := (Slices.typeSource _ _ (st c)).family
  let χ := (H.coordinates (b c).val (b c).nonnegative).chart
  let z : CutFNPositiveChildren D := fun d =>
    ((Slices.typeSource _ _ (st d)).family.coordinates _ (b d).nonnegative).chart (y d)
  let p := F.symm (x,(t,z))
  let q := BorderedWP.move P _ B k.val.val p
  have hp : F p = (x,(t,z)) := F.apply_symm_apply _
  have hq : (F q).1 = x := (hBase k p).trans (congrArg Prod.fst hp)
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep p
  have hpρ : BorderedWP.toMarkedClass ρ = p := hρ
  let _ := Aut.inner_normal
  obtain ⟨f,hf⟩ := QuotientGroup.mk_surjective k.val.val
  have hf' : mappingClassOf P Aut f = k.val.val := hf
  let τ : BorderedWP.MarkedRepresentation P L.val :=
    ⟨BorderedWP.precompose P _ f ρ,B.admissible f ρ⟩
  have hqτ : BorderedWP.toMarkedClass τ = q := by
    change _ = BorderedWP.move P _ B k.val.val p
    rw [←hf',←hpρ,BorderedWP.move,B.on_representatives]
  have get (r₀ : BorderedWP.MarkedRepresentation P L.val)
      (hr : (F (BorderedWP.toMarkedClass r₀)).1 = x) :
      ∃ u : BorderedWP.MarkedRepresentation (pieceReference W₀ D st c) (b c).val,
        u.val = restrictMarkedHolonomy (J c) r₀.val ∧
        χ (BorderedWP.toMarkedClass u) = (F (BorderedWP.toMarkedClass r₀)).2.2 c := by
    have rep := hRep r₀ c
    dsimp only at rep
    rw [hr] at rep
    obtain ⟨_,u,hu,hm⟩ := rep
    exact ⟨u,hu,hm⟩
  obtain ⟨u,hu,hU⟩ := get ρ (by rw [hpρ,hp])
  obtain ⟨v,hv,hV⟩ := get τ (by rw [hqτ,hq])
  rw [hpρ,hp] at hU
  rw [hqτ] at hV
  have hy : BorderedWP.toMarkedClass u = y c := χ.injective hU
  have ha := hMove k f hf' c (b c).val (b c).nonnegative ρ u v hu hv
  rw [hy] at ha
  change χ.symm ((F q).2.2 c) = _
  rw [←hV,χ.symm_apply_apply]
  exact ha

end WP.V5.GenuineChildCut.TightFibre
end
