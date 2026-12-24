import Papers.WP.Proof.Local.GenuineCutModuli.ActualDecoratedTwistCoordinates
import Papers.WP.Proof.Local.GenuineCutModuli.ActualChildCoordinateFibre
import Papers.WP.Proof.Local.GenuineCutModuli.PhysicalTwistActionSplitting

/-! The original action restricts to the actual fixed-length
fibres of the same measured chart and its original child readout. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped MatrixGroups ENNReal BigOperators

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

local notation "S" c:max => W₀.typeData (D.genus c) (D.boundaryCount c) (st c)
local notation "F" c:max => J.typeSource (D.genus c) (D.boundaryCount c) (st c)
local notation "L" c:max => cutLengthFace D x c
local notation "P" c:max => pieceReference W₀ D st c
local notation "K" c:max => MappingClass (P c) (S c).markingGroup
local notation "Y" c:max => BorderedWP.MarkedClass (P c) (L c).val
local notation "C" c:max =>
  ((F c).family.coordinates (L c).val (L c).nonnegative).chart.toMeasurableEquiv
local notation "T" => Fin r → ℝ
local notation "Z" => CutFNPositiveChildren D
local notation "Yprod" => ∀ c : Fin D.components,
  BorderedWP.MarkedClass (pieceReference W₀ D st c) (cutLengthFace D x c).val
local notation "ν" =>
  Measure.pi (fun c : Fin D.components => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))


variable {M : Type*} [MeasurableSpace M] {Γ : Type*} [Group Γ] [Countable Γ] [MulAction Γ M]

private def readDecoratedChildFibre
    (e : M ≃ᵐ PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D)) (p : M) :
    (Fin r → ℝ) × Yprod :=
  ((e p).2.1,fun c : Fin D.components => (C c).symm ((e p).2.2 c))

private def placeDecoratedChildFibre
    (e : M ≃ᵐ PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D))
    (t : Fin r → ℝ) (y : Yprod) : M :=
  e.symm (x,(t,fun c : Fin D.components => (C c) (y c)))

local notation "read" e:max p:max => readDecoratedChildFibre W₀ J D st x e p
local notation "place" e:max t:max y:max => placeDecoratedChildFibre W₀ J D st x e t y

set_option maxHeartbeats 1050000 in
-- The full dependent product carries each labelled component and its marked action.
/-- An actual invariant-length chart, with the literal original child
restriction and physical period action, has the original product
orbifold fibre integral for every marked unfolding partition. -/
theorem lintegral_decorated_measured_chart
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
    (f : M → ℝ≥0∞) (hf : Measurable f) (hi : ∀ (k : Γ) p, f (k • p) = f p) :
    (∫⁻ z : T × Z, f (F₀.symm (x,z)) * weight (F₀.symm (x,z)) ∂volume.prod ν) =
      ∫⁻ t in physicalTwistBox x, ∫⁻ y : PieceTuple (G := G) D x.val,
        f (F₀.symm (x,t,jointTwistCoordinates W₀ J D st x y)) ∂pieceWP (G := G) D x.val := by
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
    change F₀ (F₀.symm (x,((F₀ p).2.1,fun c : Fin D.components => (C c) ((C c).symm ((F₀
      p).2.2 c))))) = _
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
  let readF (p : T × Z) := f (F₀.symm (x,p))
  have hm : Measurable readF :=
    hf.comp (F₀.symm.measurable.comp (measurable_const.prodMk measurable_id))
  refine lintegral_decorated_child_coordinates W₀ J D st x e s hs w hW hNormalized readF hm ?_
  intro k p
  change f (decode (encode (k • decode p))) = f (decode p)
  rw [hDecEnc _ ((hBase k (decode p)).trans (hDecodeBase p)),hi]

end WP.V5.GenuineChildCut
