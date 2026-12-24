import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.PrimitiveLengthGeometryIdentification
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.OriginalWPPrimitiveLengthProcess
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutFrickeRoot
import Papers.WP.Proof.RandomGeometry.CurveLengthMeasures

/-! Exact agreement with the primitive length measure defined by the
original curve geometry on the original complete WP surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.ScreenedFiniteCap

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs}

/-- On a complete cusped WP point the literal primitive point measure
coincides with the original curve geometry's measure with unit scaling. -/
theorem originalWPPrimitiveLengthProcess_eq_curveLengthMeasure
    (D : ClassicalBorderedTypeSource S) (X : G.Moduli g n (fun _ => 0)) :
    originalWPPrimitiveLengthProcess D (fun _ => 0) (fun _ => le_rfl) X =
      WP.RandomGeometry.primitiveLengthMeasure H X 1 := by
  let P := S.referencePeripheral
  let L : Fin n → ℝ := fun _ => 0
  have hL : ∀ i, 0 ≤ L i := fun _ => le_rfl
  let e := D.toOriginal L hL
  obtain ⟨x, rfl⟩ := e.surjective X
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
  let Y := e (toModuli ρ)
  let Γ := markedImage ρ
  let Δ := B.group g n hs Y
  have hOriginal : originalWPPrimitiveLengthProcess D L hL Y = actualPrimitiveDeckLengthMeasure Γ := by
    change actualPrimitiveLengthMeasure P L (e.symm (e (toModuli ρ))) = _
    rw [e.symm_apply_apply] <;> rfl
  have hSame := BorderedWP.zero_same_labelled_source S D.family ρ
  have hE := congrFun D.zero_toOriginal (BorderedWP.toModuli ρ)
  change Y = BorderedWP.zeroToOriginal S D.family (BorderedWP.toModuli ρ) at hE
  rw [← hE] at hSame
  obtain ⟨q, hq, _⟩ := hSame
  have hGroup : (Deck Γ).map (MulAut.conj q⁻¹).toMonoidHom = Deck Δ := by
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      apply (hq _).mpr
      change q * (MulAut.conj q⁻¹) a * q⁻¹ ∈ ρ.val.hom.range
      have he : q * (MulAut.conj q⁻¹) a * q⁻¹ = a := by
        rw [MulAut.conj_apply]
        group
      rw [he]
      exact ha
    · intro hb
      refine ⟨q * b * q⁻¹, (hq b).mp hb, ?_⟩
      change (MulAut.conj q⁻¹) (q * b * q⁻¹) = b
      rw [MulAut.conj_apply]
      group
  let Q := (A.model g n Y).surface
  let C := (A.model g n Y).curves
  have hGeo := actualPrimitiveDeckLengthMeasure_eq_geometry Γ Q C (hc g n Y)
    (B.regularity g n hs Y) (pslToIsometryHom q⁻¹)
    (actual_isometric_deck_conjugacy_of_psl Γ Δ q⁻¹ hGroup)
  let w := A.primitiveEquiv g n Y
  have hPeriod (γ : H.Primitive g n Y) : C.length (w γ) = H.length γ := A.length_eq g n Y γ
  have hMeasured : actualPrimitiveDeckLengthMeasure Γ =
      Measure.sum (fun γ : H.Primitive g n Y => Measure.dirac (H.length γ)) := by
    let mass (c : C.Primitive) := Measure.dirac (C.length c)
    calc
      _ = Measure.sum mass := hGeo
      _ = Measure.sum (mass ∘ w) := (Measure.sum_comp_equiv w mass).symm
      _ = _ := by
        apply congrArg Measure.sum
        funext γ
        change Measure.dirac (C.length (w γ)) = Measure.dirac (H.length γ)
        rw [hPeriod]
  have hOne : WP.RandomGeometry.primitiveLengthMeasure H Y 1 =
      Measure.sum (fun γ : H.Primitive g n Y => Measure.dirac (H.length γ)) := by
    unfold WP.RandomGeometry.primitiveLengthMeasure WP.RandomGeometry.curveLengthMeasure
    let equiv : {γ : H.Primitive g n Y // True} ≃ H.Primitive g n Y :=
      Equiv.Set.univ (H.Primitive g n Y)
    let mass (γ : H.Primitive g n Y) := Measure.dirac (H.length γ)
    calc
      _ = Measure.sum (mass ∘ equiv) := by
        apply congrArg Measure.sum
        funext γ
        change Measure.dirac (1 * H.length γ.val) = Measure.dirac (H.length γ.val)
        rw [one_mul]
      _ = _ := Measure.sum_comp_equiv equiv mass
  exact hOriginal.trans (hMeasured.trans hOne.symm)

/-- The original inclusive primitive count is the point measure of its
physical prefix, with the exact original curve multiplicities. -/
theorem originalWPPrimitiveLengthProcess_Iic (D : ClassicalBorderedTypeSource S)
    (X : G.Moduli g n (fun _ => 0)) (a : ℝ) :
    originalWPPrimitiveLengthProcess D (fun _ => 0) (fun _ => le_rfl) X (Iic a) =
      (H.primitiveCount X a : ℝ≥0∞) := by
  rw [originalWPPrimitiveLengthProcess_eq_curveLengthMeasure,
    WP.RandomGeometry.primitiveLengthMeasure_Iic H X 1 zero_lt_one, div_one]

end WP.V5.Local.BorderedSource
