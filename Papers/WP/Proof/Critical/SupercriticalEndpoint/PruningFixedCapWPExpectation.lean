import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapNativeOrbit
import Papers.WP.Proof.Local.BorderedSource.FixedCapShoreAllocation
import Papers.WP.Proof.Local.BorderedSource.ReferencePositivePlanarOrbitMeasure

/-! The paper's actual positive-cuff attachment statistic after the ordinary
fixed-external-length single-curve integration. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicModel.CompleteFiniteType

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
  {M : HuangBorderedModuliFamily.{u,v,w} G}
  (N : ClassicalBorderedWPSource W M) (a l : ℕ) (hs : Stable 0 (a+l+1))

local notation "k" => a+l
local notation "S₀" => W.typeData 0 (a+l+1) hs
local notation "R" => ClassicalWPTypeSource.reference S₀
local notation "P₀" => ClassicalWPTypeSource.referencePeripheral S₀
local notation "M₀" => ClassicalWPTypeSource.markingGroup S₀
local notation "D" => N.slices.typeSource 0 (a+l+1) hs

/-- Q.7's actual area-filtered primitive statistic has the exact original
normalized fixed-cuff kernel. The explicit measure input is the ordinary
Mirzakhani fixed-vector, single-curve formula for all nonnegative Borel tests. -/
theorem actual_fixed_positive_cap_away_cutoff_wp
    (U : ClassicalFixedPositivePlanarOrbitIntegration (a:=a) (l:=l) D)
    (l₀ : SL2Lift (Deck (R).val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    (hCap : ClosedPlanarBoundaryCapping)
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l₀.group univ ≠ ⊤)
    (hg : geometricGenus l₀.group hf = 0)
    (ha : 1 ≤ a) (hl : 2 ≤ l) (L : ℝ) (hL : 0 < L)
    (d : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    let x : Fin 1 → ℝ := fun _ => L
    let L₀ := carrierBoundaryLengths k x
    let μ := G.wpMeasure 0 (a+l+1) L₀
    let test (X : G.Moduli 0 (a+l+1) L₀) :=
      let Y := M.realize 0 k 1 hs x (fun _ => hL) X
      let root := curveParam Y.model (Y.boundary.curve (Y.boundaryIndex 0)) 0
      ∑ γ ∈ Y.model.curves.short d,
        if SimpleTrace Y.model γ ∧ Y.model.curves.trace γ ⊆ intrinsicInterior Y.model ∧
          (Y.model.surface.area ((Y.model.curves.trace γ)ᶜ \
            connectedComponentIn (Y.model.curves.trace γ)ᶜ root)).toReal =
              2 * Real.pi * ((l : ℝ)-1)
        then F (Y.model.curves.length γ) else 0
    Measurable test ∧ (∫⁻ X, test X ∂(μ univ)⁻¹ • μ) =
      ∫⁻ t in Ioc 0 d, F t * ENNReal.ofReal (planarCapWPAllocationRatio G a l L t * t) := by
  classical
  dsimp only
  let x : Fin 1 → ℝ := fun _ => L
  let L₀ := carrierBoundaryLengths k x
  let h₀ := carrier_lengths_nonnegative k x (fun _ => hL)
  let E := (D).toOriginal L₀ h₀
  let J := {I : Finset (Fin k) // I.card = l}
  have hCard (I : J) : 2 ≤ I.val.card := by simpa only [I.property] using hl
  have hProper (I : J) : I.val.card < k := by rw [I.property]; omega
  let src (I : J) := original_fixed_cap_labelled_word_measure_test N k hs l₀ hCap hf hg I.val
    (hCard I) (hProper I)
  let b (I : J) : PSLAxis (R).val := (src I).choose
  let chart := (D).family.coordinates L₀ h₀
  let coords : PositiveFNDomain 0 (a+l+1) :=
    ⟨(fun _ => 1,fun _ => 0),fun _ => zero_lt_one⟩
  obtain ⟨ρ₀,_⟩ := Quot.exists_rep (chart.chart.symm coords)
  have hSplit (I : J) : HasPositivePlanarReferenceSplit (a:=a) (l:=l) (S:=S₀) L hL (b I) I.val := by
    let Γ := BorderedWP.markedImage ρ₀
    let l₁ := CoherentLift.classicalLift (Deck Γ) Γ.property.2
    let _ : IsCancelSMul (Deck Γ) ℍ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    let _ : DiscreteTopology l₁.group := CoherentLift.lift_discrete (Deck Γ) l₁
    let _ : IsCancelSMul l₁.group ℍ := CoherentLift.lift_free (Deck Γ) l₁
    obtain ⟨b',hWord,hS⟩ := (src I).choose_spec.1 x (fun _ => hL) ρ₀ l₁
    exact ⟨ρ₀,b',hWord,hS⟩
  obtain ⟨D₀,_,_⟩ := actual_reference_marked_loop_for_label_subset P₀ l₀ hCap hf hg ∅
  let f (X : G.Moduli 0 (a+l+1) L₀) :=
    ∑ I : J, referenceOrbitLengthTest M₀ (b I).deck ((Iic d).indicator F) (E.symm X)
  have hOrbit := fixed_positive_planar_allocated_orbit_sum_original_WP (D) U ha hl L hL d b hSplit F hF
  change Measurable f ∧ (∫⁻ X, f X ∂_) = _ at hOrbit
  let test (X : G.Moduli 0 (a+l+1) L₀) :=
    let Y := M.realize 0 k 1 hs x (fun _ => hL) X
    let root := curveParam Y.model (Y.boundary.curve (Y.boundaryIndex 0)) 0
    ∑ γ ∈ Y.model.curves.short d,
      if SimpleTrace Y.model γ ∧ Y.model.curves.trace γ ⊆ intrinsicInterior Y.model ∧
        (Y.model.surface.area ((Y.model.curves.trace γ)ᶜ \
          connectedComponentIn (Y.model.curves.trace γ)ᶜ root)).toReal =
            2 * Real.pi * ((l : ℝ)-1)
      then F (Y.model.curves.length γ) else 0
  have hSame : test = f := by
    funext X
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep (E.symm X)
    have hX : nativeSourcePoint N.slices 0 k 1 hs x (fun _ => hL) ρ = X :=
      (congrArg E hρ).trans (E.apply_symm_apply X)
    subst X
    let Y := nativeAt N.slices M 0 k 1 hs x (fun _ => hL) ρ
    let C := N.native.core 0 k 1 hs x (fun _ => hL) ρ
    let Γ := BorderedWP.markedImage ρ
    let l₁ := CoherentLift.classicalLift (Deck Γ) Γ.property.2
    have hB : Y.model.boundaries = 1 := by
      simpa only [Fintype.card_fin] using (Fintype.card_congr Y.boundaryIndex).symm
    let native (I : Finset (Fin k)) : ℝ≥0∞ :=
      ∑ γ ∈ Y.model.curves.short d,
        if SimpleTrace Y.model γ ∧ Y.model.curves.trace γ ⊆ intrinsicInterior Y.model ∧
          FixedCapAxisSplit (fun _ => hL) ρ (C.markedAxisEquiv.symm (Y.model.curves.representative γ)) I
        then F (Y.model.curves.length γ) else 0
    calc
      _ = ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard l, native I :=
        actual_fixed_cap_area_cutoff_eq_labelled_sums S₀ l₀ D₀ x (fun _ => hL) ρ l₁
          C Y.boundary hB (Y.boundaryIndex 0) l d F
      _ = ∑ I : J, native I.val := (fixed_cap_allocation_sum_eq_powersetCard k l native).symm
      _ = _ := by
        unfold f
        apply Finset.sum_congr rfl
        intro I _
        rw [show E.symm (nativeSourcePoint N.slices 0 k 1 hs x (fun _ => hL) ρ) =
          BorderedWP.toModuli ρ from E.symm_apply_apply _]
        have h := ((src I).choose_spec.2 x (fun _ => hL) d).2 ρ F
        have hTest : (Iic d).indicator F = (fun t => if t ≤ d then F t else 0) := by
          funext t
          simp only [Set.indicator_apply,Set.mem_Iic]
        rw [hTest]
        exact h.symm
  change Measurable test ∧ (∫⁻ X, test X ∂_) = _
  rw [hSame]
  exact hOrbit

end WP.V5.Stage1.PruningAttachment
