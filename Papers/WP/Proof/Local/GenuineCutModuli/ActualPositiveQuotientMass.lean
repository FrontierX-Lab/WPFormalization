import Papers.WP.Proof.Local.GenuineCutModuli.ActualChildOrbifoldFibre
import Papers.WP.Proof.Local.GenuineCutModuli.MeasuredChildOrbitProduct
import Papers.WP.Proof.Local.GenuineCutModuli.PhysicalTwistOrbitFubini
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.QuotientMeasureRelabelling
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedCutJointCoordinates
import Papers.WP.Proof.Local.GenuineCutModuli.PositiveCutFNCoordinateProduct
import Papers.WP.Proof.Local.GenuineCutModuli.PhysicalTwistActionSplitting
/-! Actual child quotient masses on a positive external face, including the twist lattice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.BoundaryRelabelProposal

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
local notation "H" c:max => MappingClass (P c) (S c).markingGroup
local notation "Y" c:max => BorderedWP.MarkedClass (P c) (L c).val
local notation "Q" c:max => G.Moduli (D.genus c) (D.boundaryCount c) (L c).val
local notation "μ" c:max =>
  BorderedWP.markedFNMeasure ((F c).family.coordinates (L c).val (L c).nonnegative)
local notation "ν" c:max => G.wpMeasure (D.genus c) (D.boundaryCount c) (L c).val
local notation "q" c:max => (F c).originalChildQuotient (L c).val (L c).nonnegative


set_option maxHeartbeats 1500000 in
-- The integral is over the dependent product of all original orbifold quotient charts.
/-- The fixed-length quotient of the full marked child product uses each
child's own original WP orbifold measure. The physical box contributes the
product of its true primitive lengths. -/
theorem lintegral_positive_child_product_with_physical_periods
    {K : Type*} [Group K] [Countable K]
    [MulAction K ((Fin r → ℝ) × (∀ c, Y c))]
    (e : (∀ c, H c) × (Fin r → ℤ) ≃ K)
    (shift : (∀ c, H c) → (∀ c, Y c) → Fin r → ℝ)
    (hAct :
      let _ (c : Fin D.components) : MulAction (H c) (Y c) :=
        ((F c).family.action (L c).val (L c).nonnegative).action
      ∀ h m t y, e (h,m) • (t,y) = (shift h y + physicalTwistPeriodVector x m + t,h • y))
    (weight : ((Fin r → ℝ) × (∀ c, Y c)) → ℝ≥0∞) (hw : Measurable weight)
    (hWeight : ∀ p, (∑' k : K, weight (k • p)) = 1)
    (f : (∀ c, Q c) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (fun c => (q c) (p.2 c)) * weight p ∂volume.prod (Measure.pi fun c => μ c)) =
      (∫⁻ y, f y ∂(Measure.pi fun c => ν c)) * ∏ i, ENNReal.ofReal (x.val i) := by
  let _ (c : Fin D.components) : MulAction (H c) (Y c) :=
    ((F c).family.action (L c).val (L c).nonnegative).action
  classical
  let _ (c : Fin D.components) : Countable (H c) :=
    mappingClass_countable (F c).family (L c).val (L c).nonnegative
  let _ (c : Fin D.components) : IsFiniteMeasure (ν c) :=
    ⟨lt_top_iff_ne_top.mpr (G.finite_volume _ _ _ (st c) (L c).nonnegative)⟩
  let _ (c : Fin D.components) : SigmaFinite (μ c) := by
    let _ : SigmaFinite (positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)) :=
      SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
        rw [positiveCoordinateMeasure_map]; infer_instance)
    unfold BorderedWP.markedFNMeasure
    let chart := ((F c).family.coordinates (L c).val (L c).nonnegative).chart
    exact chart.symm.toMeasurableEquiv.measurableEmbedding.sigmaFinite_map
  have hπ : ∀ c : Fin D.components, Measurable (q c) :=
    fun c => (F c).measurable_originalChildQuotient (L c).val (L c).nonnegative
  let π (y : ∀ c, Y c) : (∀ c, Q c) := fun c => (q c) (y c)
  have hπMeas : Measurable π := measurable_pi_iff.mpr fun c => (hπ c).comp (measurable_pi_apply c)
  choose σ hσ hRight using fun c : Fin D.components =>
    (F c).exists_measurable_originalChildQuotient_section (L c).val (L c).nonnegative
  let s (y : (∀ c, Q c)) (c : Fin D.components) : Y c := σ c (y c)
  have hs : Measurable s := measurable_pi_iff.mpr fun c => (hσ c).comp (measurable_pi_apply c)
  have hS : RightInverse s π := fun y => funext fun c => hRight c (y c)
  have hOrbit (y z : ∀ c, Y c) : π y = π z ↔ ∃ h : ∀ c, H c, h • y = z := by
    let hEq (c : Fin D.components) := (F c).originalChildQuotient_eq_iff
      (L c).val (L c).nonnegative (y c) (z c)
    constructor
    · intro h
      choose k hk using fun c : Fin D.components => (hEq c).mp (congrFun h c)
      exact ⟨k,funext hk⟩
    · rintro ⟨k,hk⟩
      exact funext fun c => (hEq c).mpr ⟨k c,congrFun hk c⟩
  have hPres (k : ∀ c, H c) : MeasurePreserving (fun y : ∀ c, Y c => k • y)
      (Measure.pi fun c => μ c) (Measure.pi fun c => μ c) :=
    measurePreserving_pi (fun c => μ c) (fun c => μ c) fun c =>
      ((F c).family.charts (L c).val (L c).nonnegative).marked_invariant (k c)
  let C := measuredOrbitCharts_pi (fun c => μ c) (fun c => ν c) (fun c => q c) hπ
    (fun c => (F c).originalChildOrbitCharts (L c).val (L c).nonnegative)
  rw [←volume_physicalTwistBox x]
  exact lintegral_physical_twist_and_child_orbits x (Measure.pi fun c => μ c)
    ((Measure.pi fun c => ν c)) π s hπMeas hs hS hOrbit hPres C e shift hAct weight hw hWeight f hf

end WP.V5.GenuineChildCut

namespace WP.V5.GenuineChildCut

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
theorem lintegral_positive_child_coordinate_fibre
    {Γ : Type*} [Group Γ] [Countable Γ] [MulAction Γ (T × (∀ c, Y c))]
    (e : (∀ c, K c) × (Fin r → ℤ) ≃ Γ)
    (shift : (∀ c, K c) → (∀ c, Y c) → T)
    (hAct :
      let _ (c : Fin D.components) : MulAction (K c) (Y c) :=
        ((F c).family.action (L c).val (L c).nonnegative).action
      ∀ h m t y, e (h,m) • (t,y) = (shift h y + physicalTwistPeriodVector x m + t,h • y))
    (weight : T × Z → ℝ≥0∞) (hw : Measurable weight)
    (hWeight : ∀ p : T × (∀ c, Y c), (∑' k : Γ,
      weight ((k • p).1,fun c => (C c) ((k • p).2 c))) = 1) :
    (∫⁻ p : T × Z, weight p ∂volume.prod (Measure.pi fun c => ν c)) =
      (Measure.pi fun c => G.wpMeasure (D.genus c) (D.boundaryCount c) (L c).val) univ *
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
  rw [←hp.lintegral_comp hw]
  have hOne := lintegral_positive_child_product_with_physical_periods W₀ J D st x b
    e shift hAct w hw' hWeight (fun _ => 1) measurable_const
  simp only [one_mul,lintegral_const] at hOne
  exact hOne

end WP.V5.GenuineChildCut

namespace WP.V5.GenuineChildCut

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
theorem lintegral_positive_measured_chart_child_fibre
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
    (hWeight : ∀ p : M, (∑' k : Γ, weight (k • p)) = 1) :
    (∫⁻ z : T × Z, weight (F₀.symm (x,z)) ∂volume.prod ν) =
      (Measure.pi fun c => G.wpMeasure (D.genus c) (D.boundaryCount c) (L c).val) univ *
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
  exact lintegral_positive_child_coordinate_fibre W₀ J D st x b e s hs w hW hNormalized

end WP.V5.GenuineChildCut
