import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCapCardinality
import Papers.WP.Proof.RandomGeometry.CurveLengthPointMeasures
import Papers.WP.Proof.Probability.PoissonClusterMeasurability

/-! Locally finite point measures of the genuine native planar waists. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

open Set MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Classical Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.Probability WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Probability.PoissonCluster

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (X : G.Moduli g n (fun _ => 0))
local notation "B" => A.model g n X

section Lift

variable (L : SL2Lift (sourceDeck (A.model g n X).surface)) (labels : Fin n ≃ ParabolicCuspClass L.group)

/-- The genuine one-waist cap type at its exact physical waist length.
Its definition makes no bounded observation window part of the type. -/
def IsNativePlanarWaistAtLift (k : ℕ) (γ : (B).curves.Primitive) : Prop :=
  ∃ s : NativePlanarStarCandidatesAtLift A hc T ((B).curves.length γ) X (fun _ : Fin 1 => k) L labels,
    s.2.val.val 0 = γ

/-- Change only the length cutoff of a native cap tuple, preserving its
original physical waist and the exact same descriptor. -/
def nativePlanarWaistRewindowAtLift (k : ℕ) {W V : ℝ}
    (s : NativePlanarStarCandidatesAtLift A hc T W X (fun _ : Fin 1 => k) L labels)
    (hLen : (B).curves.length (s.2.val.val 0) ≤ V) :
    NativePlanarStarCandidatesAtLift A hc T V X (fun _ : Fin 1 => k) L labels := by
  let σ := s.2.val
  let τ : Window B 1 V := ⟨σ.val,σ.property.1,σ.property.2.1,σ.property.2.2.1,
    fun i => by simpa only [Fin.eq_zero i] using hLen⟩
  exact ⟨s.1,τ,s.2.property⟩

private def lengthTypeEquivNativeWaist (k : ℕ) (W : ℝ) :
    {γ : (B).curves.Primitive // (B).curves.length γ ≤ W ∧ IsNativePlanarWaistAtLift A hc T X L labels k γ} ≃
      NativePlanarStarCandidatesAtLift A hc T W X (fun _ : Fin 1 => k) L labels := by
  let M := {γ : (B).curves.Primitive // (B).curves.length γ ≤ W ∧ IsNativePlanarWaistAtLift A hc T X L labels k γ}
  let f (γ : M) :=
    nativePlanarWaistRewindowAtLift A hc T X L labels k γ.property.2.choose
      (γ.property.2.choose_spec.symm ▸ γ.property.1)
  have hf (γ : M) : (f γ).2.val.val 0 = γ.val := γ.property.2.choose_spec
  let h (s : NativePlanarStarCandidatesAtLift A hc T W X (fun _ : Fin 1 => k) L labels) : M :=
    ⟨s.2.val.val 0,s.2.val.property.2.2.2 0,nativePlanarWaistRewindowAtLift A hc T X L labels k s le_rfl,rfl⟩
  refine ⟨f,h,fun γ => Subtype.ext (hf γ),fun s => ?_⟩
  have hinj : Function.Injective (fun t :
      NativePlanarStarCandidatesAtLift A hc T W X (fun _ : Fin 1 => k) L labels =>
      t.2.val.val 0) := by
    rintro ⟨o, σ⟩ ⟨p, τ⟩ hWaist
    have hTuple : σ.val = τ.val := Subtype.ext (funext fun i => Fin.eq_zero i ▸ hWaist)
    have hOrbit : o = p := Subtype.ext (T.cut_classifies _ _
      ⟨σ.property.some.symm.trans (hTuple ▸ τ.property.some)⟩)
    subst p
    exact congrArg (Sigma.mk o) (Subtype.ext hTuple)
  exact hinj (hf (h s))

variable (k : ℕ) (q : ℝ)
local notation "Planar" => {γ : (B).curves.Primitive // IsNativePlanarWaistAtLift A hc T X L labels k γ}
local notation "atom" γ:max => Real.toNNReal (q*(B).curves.length ((γ).val))

private def nativeWaistPrefixEquiv (hq : 0 < q) (U : ℝ≥0) :
    {γ : Planar // atom γ ≤ U} ≃
      NativePlanarStarCandidatesAtLift A hc T ((U:ℝ)/q) X (fun _ : Fin 1 => k) L labels :=
  (show {γ : Planar // atom γ ≤ U} ≃
      {γ : (B).curves.Primitive // (B).curves.length γ ≤ (U:ℝ)/q ∧ IsNativePlanarWaistAtLift A hc T X L labels k γ} from
    { toFun := fun γ => ⟨γ.val.val,
        (le_div_iff₀ hq).mpr (by simpa only [mul_comm] using Real.toNNReal_le_iff_le_coe.mp γ.property),
        γ.val.property⟩
      invFun := fun γ => ⟨⟨γ.val,γ.property.2⟩, Real.toNNReal_le_iff_le_coe.mpr
        (by simpa only [mul_comm] using (le_div_iff₀ hq).mp γ.property.1)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (lengthTypeEquivNativeWaist A hc T X L labels k _)

/-- The local finite length point measure on the actual native planar
waists, with the original primitive multiplicities. -/
def nativePlanarLengthPointMeasureAtLift (hq : 0 < q) : PointMeasure ℝ≥0 := by
  let μ := Measure.sum (fun γ : Planar => Measure.dirac (atom γ))
  have hFinite (U : ℝ≥0) : Finite {γ : Planar // atom γ ≤ U} :=
    Finite.of_equiv _ (nativeWaistPrefixEquiv A hc T X L labels k q hq U).symm
  have hLoc : IsLocallyFiniteMeasure μ := ⟨fun u => by
    let : Finite {γ : Planar // atom γ ∈ Iic (u+1)} := hFinite (u+1)
    refine ⟨Iic (u+1),Iic_mem_nhds (by simp),?_⟩
    rw [show μ (Iic (u+1)) = _ from sum_dirac_apply_eq_natCard _ _ measurableSet_Iic]
    exact ENNReal.natCast_lt_top _⟩
  letI : IsLocallyFiniteMeasure μ := hLoc
  refine ⟨μ,hLoc,inferInstance,?_⟩
  intro B₁ hB₁ hCompact
  obtain ⟨U,hU⟩ := hCompact.bddAbove.mono subset_closure
  let := hFinite U
  let f : {γ : Planar // atom γ ∈ B₁} → {γ : Planar // atom γ ≤ U} :=
    fun γ => ⟨γ.val,hU γ.property⟩
  let := Finite.of_injective f (fun a b he =>
    Subtype.ext (congrArg (fun x : {γ : Planar // atom γ ≤ U} => x.val) he))
  exact ⟨_,sum_dirac_apply_eq_natCard _ B₁ hB₁⟩

end Lift

/-- The original one-waist cap predicate on the chosen lift. -/
abbrev IsNativePlanarWaist (k : ℕ) (γ : (B).curves.Primitive) : Prop :=
  IsNativePlanarWaistAtLift A hc T X (chosenSourceLift (B).surface) (β X) k γ

/-- Change only the length cutoff of the original cap tuple. -/
abbrev nativePlanarWaistRewindow (k : ℕ) {W V : ℝ}
    (s : NativePlanarStarCandidates A hc T β W X (fun _ : Fin 1 => k))
    (hLen : (B).curves.length (s.2.val.val 0) ≤ V) :
    NativePlanarStarCandidates A hc T β V X (fun _ : Fin 1 => k) :=
  nativePlanarWaistRewindowAtLift A hc T X (chosenSourceLift (B).surface) (β X) k s hLen

variable (k : ℕ) (q : ℝ)
local notation "Planar" => {γ : (B).curves.Primitive // IsNativePlanarWaist A hc T β X k γ}
local notation "atom" γ:max => Real.toNNReal (q*(B).curves.length ((γ).val))

/-- The original point measure specialized to the chosen source lift. -/
abbrev nativePlanarLengthPointMeasure (hq : 0 < q) : PointMeasure ℝ≥0 :=
  nativePlanarLengthPointMeasureAtLift A hc T X (chosenSourceLift (B).surface) (β X) k q hq

/-- Every score prefix of the actual measure counts the same native finite
waist list used by the genuine cut integration law. -/
theorem nativePlanarLengthPointMeasure_prefix_count (hq : 0 < q) (U : ℝ≥0) :
    (nativePlanarLengthPointMeasure A hc T β X k q hq).count ℝ≥0 (nnrealPrefixWindow U) =
      Fintype.card (NativePlanarStarCandidates A hc T β ((U:ℝ)/q) X (fun _ : Fin 1 => k)) := by
  let E := nativeWaistPrefixEquiv A hc T X (chosenSourceLift (B).surface) (β X) k q hq U
  let : Finite {γ : Planar // atom γ ∈ Iic U} := Finite.of_equiv _ E.symm
  apply Nat.cast_injective (R:=ℝ≥0∞)
  rw [←PointMeasure.count_spec]
  change Measure.sum (fun γ : Planar => Measure.dirac (atom γ)) (Iic U) = _
  rw [sum_dirac_apply_eq_natCard _ _ measurableSet_Iic]
  change (Nat.card {γ : Planar // atom γ ≤ U}:ℝ≥0∞) = _
  rw [Nat.card_congr E,Nat.card_eq_fintype_card]

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T)

include Slices MI in
theorem nativePlanarLengthPointMeasure_measurable (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgree A hc β W₀ (show WP.Stable g n by unfold WP.Stable; omega))
    (hq : 0 < q) :
    Measurable (fun Y : G.Moduli g n (fun _ => 0) => nativePlanarLengthPointMeasure A hc T β Y k q hq) := by
  apply pointMeasure_measurable_of_prefix_counts
  intro U
  simp_rw [nativePlanarLengthPointMeasure_prefix_count]
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  have h11 : (g,n) ≠ (1,1) := fun h => by have hh := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have hh := congrArg Prod.snd h; omega
  have hm := (native_one_waist_window_count_law A hc T β W₀ Slices MI hs (by omega)
    hLabels h11 h20 k ((U:ℝ)/q)).1
  have he : nativePlanarStarWindowCount A hc T β (fun _ : Fin 1 => k) ((U:ℝ)/q) =
      fun Y => (Fintype.card (NativePlanarStarCandidates A hc T β ((U:ℝ)/q) Y
        (fun _ : Fin 1 => k)):ℝ≥0∞) :=
    funext (fun Y => native_planar_star_window_count_eq_card A hc T β ((U:ℝ)/q) Y _)
  rw [he] at hm
  exact (MeasurableEmbedding.natCast (α:=ℝ≥0∞)).measurable_comp_iff.mp hm

end WP.V5.DenseCapCount
