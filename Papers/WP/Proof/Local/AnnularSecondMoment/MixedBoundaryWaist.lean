import Papers.WP.Proof.Local.AnnularSecondMoment.MixedPhysicalMean
import Papers.WP.Proof.Local.NonannularPairPartition.Positive
import Papers.WP.Proof.Local.NativeRootBudget.Source
import Papers.WP.Proof.Local.ParabolicMean.Arithmetic

/-! A coincident annular waist is one unoriented physical boundary edge.
The actual carrier's root cap bounds the number of such coincidences. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

universe u v w
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.RawFibre
open WP.V5.Local.ParabolicMean WP.V5.Local.SupportConjugation WP.V5.Local.AnnularVariance WP.V5.AnnularMean
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NonannularPairPartition WP.V5.Stage1.TrueCutRecording
open WP.V5.OuterSigned WP.V5.CarrierCut WP.V5.CarrierRootedCut WP.V5.BoundedCodes WP.V5.NativeRootBudget
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

section Physical
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable {n : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group) (SP : SupportingPieceClassics B hc)

/-- Count a coincident waist once per actual carrier, even when its two
boundary germs project to one physical simple geodesic. -/
def physicalMixedBoundaryWaistSum (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' Y : CarrierImage B hc SP, physicalCarrierFibre B hc h SP R j f Y *
    ∑ γ ∈ boundaryCatalogue B (normalizedPiece B hc l SP Y),
      if B.curves.length γ ≤ L then q (B.curves.length γ) else 0

include beta in
/-- All possible boundary coincidences are bounded by the same fixed
physical core cap and the actual unnormalized nonannular fibre sum. -/
theorem physical_boundary_waist_sum_le_source
    (R L : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (q : ℝ → ℝ≥0∞)
    (J : ℝ≥0∞) (hJ : ∀ t, q t ≤ J) :
    physicalMixedBoundaryWaistSum B hc h l SP R L j f q ≤
      ((rootCap R j+2 : ℕ) : ℝ≥0∞)*J*sourceNN B hc h R j f := by
  rw [actual_sourceNN_eq_physical_carrier_sum B hc h SP R j hj f hf,← ENNReal.tsum_mul_left]
  unfold physicalMixedBoundaryWaistSum
  apply ENNReal.tsum_le_tsum
  intro Y
  by_cases hn : physicalCarrierFibre B hc h SP R j f Y = 0
  · rw [hn,zero_mul,mul_zero]
  let a := carrierRecord B hc l beta SP Y
  have hAct : starFibre B hc l beta h R j f a ≠ 0 := by
    change carrierNativeFibre B hc h l beta SP R j f Y ≠ 0
    rw [carrierNativeFibre_eq_physical B hc h l beta SP R j f hf Y]
    exact hn
  have hCap : (boundaryCatalogue B (normalizedPiece B hc l SP Y)).card ≤ rootCap R j+2 :=
    nonzero_star_edge_count B hc h l beta R hR j f hf a hAct
  have hSum : (∑ γ ∈ boundaryCatalogue B (normalizedPiece B hc l SP Y),
      if B.curves.length γ ≤ L then q (B.curves.length γ) else 0) ≤
        ((rootCap R j+2 : ℕ) : ℝ≥0∞)*J := by
    calc
      _ ≤ ∑ _ ∈ boundaryCatalogue B (normalizedPiece B hc l SP Y),J := by
        apply Finset.sum_le_sum
        intro γ _
        split_ifs
        · exact hJ _
        · exact bot_le
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul' (by exact_mod_cast hCap) le_rfl
  exact (mul_le_mul' le_rfl hSum).trans_eq (mul_comm _ _)

end Physical

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB)

variable {g n : ℕ} (hs : WP.Stable g n)

def originalPhysicalMixedBoundaryWaistSum (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  physicalMixedBoundaryWaistSum B (hcA g n X) (SB.regularity g n hs X) l
    (FinitePrimitive.originalSupportingPieces B (hcA g n X) l) R L j f q

/-- A uniform physical waist multiplicity gives a deterministic linear
bound on the original weighted mixed statistic. -/
theorem original_mixed_wp_pointwise_rate
    (R S : ℝ) (hR : 0 ≤ R) (j k : ℕ) (hk : 0 < k)
    (gs ns : ℕ → ℕ) (hst : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (N : ℕ)
    (Z : ∀ m, ((Fin j → PSL2) → ℝ≥0∞) → (ℝ → ℝ≥0∞) →
      G.Moduli (gs m) (ns m) (fun _ => 0) → ℝ≥0∞)
    (hZ : ∀ m f, Measurable f → ∀ q J, (∀ L, q L ≤ J) →
      ∀ X : G.Moduli (gs m) (ns m) (fun _ => 0),
        Z m f q X ≤ (N : ℝ≥0∞)*J*
          sourceNN (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
            (SB.regularity (gs m) (ns m) (hst m) X) R j f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
      ∀ (f : BorelWindowTest R j) (q : BorelWindowTest S k) (K J : ℝ),
        0 ≤ K → 0 ≤ J → (∀ t, |f.val t| ≤ K) → (∀ t, |q.val t| ≤ J) →
        ∀ X, Z m (fun a => ENNReal.ofReal (extendWindowTest f.val a))
          (fun L => ENNReal.ofReal |annularWeight S k q.val L|) X ≤
          ENNReal.ofReal (C*K*J*(gs m : ℝ)) := by

  obtain ⟨M,hM⟩ := sourceNN_uniform_bound.{u,w} R hR
  obtain ⟨D,hD,hUniform⟩ := actual_annular_weight_uniform_bound S
  let a := 2*Real.pi*(3+lam)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let C := (N : ℝ)*D*(M:ℝ)^j*a
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  have hRatio : ∀ᶠ m in atTop, (ns m : ℝ)/(gs m : ℝ) < lam+1 :=
    hd.eventually (gt_mem_nhds (by linarith : lam < lam+1))
  filter_upwards [hg.eventually_ge_atTop 1,hRatio] with m hg₁ hr
  intro f q K J hK hJ hf hq
  let g := gs m
  let n := ns m
  let st := hst m
  let fN := fun a => ENNReal.ofReal (extendWindowTest f.val a)
  let qN := fun L => ENNReal.ofReal |annularWeight S k q.val L|
  have hfN : Measurable fN := (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
  have hfB (a : Fin j → PSL2) : fN a ≤ ENNReal.ofReal K := by
    apply ENNReal.ofReal_le_ofReal
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound f.val K hK
      (fun t => by simpa only [Real.norm_eq_abs] using hf t) a
  have hqB (L : ℝ) : qN L ≤ ENNReal.ofReal (D*J) := by
    apply ENNReal.ofReal_le_ofReal
    simpa only [max_eq_left hJ] using hUniform k hk q.val q.property.1 J hq L
  have hg₀ : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hArea : physicalArea g n ≤ a*g := by
    have hn : (n:ℝ) < (lam+1)*(g:ℝ) := (div_lt_iff₀ hg₀).mp hr
    unfold physicalArea a
    rw [mul_assoc (2*Real.pi) (3+lam) (g : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [hn]
  intro X
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  have hs := hZ m fN hfN qN _ hqB X
  have ht := hM B (hcA g n X) (SB.regularity g n st X) l j fN _ hfB
  have hB : B.surface.area univ ≤ ENNReal.ofReal (a*g) := by
    rw [← SB.area_eq_source g n st X,SB.actualArea g n st X]
    exact ENNReal.ofReal_le_ofReal hArea
  refine (hs.trans (mul_le_mul' le_rfl (ht.trans (mul_le_mul' le_rfl hB)))).trans_eq ?_
  have hEq : ENNReal.ofReal (C*K*J*(g:ℝ)) =
      (N : ℝ≥0∞)*ENNReal.ofReal (D*J)*
        (((M:ℝ≥0∞)^j)*ENNReal.ofReal K*ENNReal.ofReal (a*g)) := by
    rw [show C*K*J*(g:ℝ) = (N : ℝ)*(D*J)*((M:ℝ)^j*K*(a*g)) from by
      dsimp only [C]; ring]
    repeat rw [ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  exact hEq.symm

/-- Integrate a uniform physical waist multiplicity against the original
carrier fibres. Both test bounds stay outside the WP expectation. -/
theorem original_mixed_wp_mean_rate_of_pointwise
    (R S : ℝ) (hR : 0 ≤ R) (j k : ℕ) (hk : 0 < k)
    (gs ns : ℕ → ℕ) (hst : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (N : ℕ)
    (Z : ∀ m, ((Fin j → PSL2) → ℝ≥0∞) → (ℝ → ℝ≥0∞) →
      G.Moduli (gs m) (ns m) (fun _ => 0) → ℝ≥0∞)
    (hZ : ∀ m f, Measurable f → ∀ q J, (∀ L, q L ≤ J) →
      ∀ X : G.Moduli (gs m) (ns m) (fun _ => 0),
        Z m f q X ≤ (N : ℝ≥0∞)*J*
          sourceNN (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
            (SB.regularity (gs m) (ns m) (hst m) X) R j f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
      ∀ (f : BorelWindowTest R j) (q : BorelWindowTest S k) (K J : ℝ),
        0 ≤ K → 0 ≤ J → (∀ t, |f.val t| ≤ K) → (∀ t, |q.val t| ≤ J) →
        (∫⁻ X, Z m (fun a => ENNReal.ofReal (extendWindowTest f.val a))
          (fun L => ENNReal.ofReal |annularWeight S k q.val L|) X ∂wpProbability G (gs m) (ns m)) ≤
          ENNReal.ofReal (C*K*J*(gs m : ℝ)) := by
  obtain ⟨C,hC,hPoint⟩ := original_mixed_wp_pointwise_rate A hcA (SB := SB)
    R S hR j k hk gs ns hst hg lam hlam hd N Z hZ
  refine ⟨C,hC,?_⟩
  filter_upwards [hPoint] with m hm
  intro f q K J hK hJ hf hq
  calc
    _ ≤ ∫⁻_X : G.Moduli (gs m) (ns m) (fun _=>0), ENNReal.ofReal (C*K*J*(gs m:ℝ))
      ∂wpProbability G (gs m) (ns m) := lintegral_mono (hm f q K J hK hJ hf hq)
    _ ≤ _ := by
      rw [lintegral_const]
      by_cases hMass : G.wpMeasure (gs m) (ns m) (fun _ => 0) univ = 0
      · simp [wpProbability,Measure.smul_apply,hMass]
      · let _ := wpProbability_isProbabilityMeasure G (gs m) (ns m) (hst m) hMass
        rw [measure_univ,mul_one]

include W0 in
/-- The mixed nonleading coincidence terms have the paper's uniform
linear WP bound with both genuine rooted fibres inserted. -/
theorem original_physical_mixed_boundary_waist_rate
    (R S : ℝ) (hR : 0 ≤ R) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (gs ns : ℕ → ℕ) (hst : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
      ∀ (f : BorelWindowTest R j) (q : BorelWindowTest S k) (K J : ℝ),
        0 ≤ K → 0 ≤ J → (∀ t, |f.val t| ≤ K) → (∀ t, |q.val t| ≤ J) →
        (∫⁻ X, originalPhysicalMixedBoundaryWaistSum A hcA (SB:=SB) (hst m) R S j
          (fun a => ENNReal.ofReal (extendWindowTest f.val a))
          (fun L => ENNReal.ofReal |annularWeight S k q.val L|) X ∂wpProbability G (gs m) (ns m)) ≤
          ENNReal.ofReal (C*K*J*(gs m : ℝ)) := by
  apply original_mixed_wp_mean_rate_of_pointwise A hcA (SB := SB)
    R S hR j k hk gs ns hst hg lam hlam hd (rootCap R j+2)
  intro m f hf q J hJ X
  let B := A.model (gs m) (ns m) X
  let l := chosenSourceLift B.surface
  exact physical_boundary_waist_sum_le_source B (hcA (gs m) (ns m) X)
    (SB.regularity (gs m) (ns m) (hst m) X) l (sourceCuspEquiv W0 _ _ (hst m) X)
    (FinitePrimitive.originalSupportingPieces B (hcA (gs m) (ns m) X) l)
    R S hR j hj f hf q J hJ

end WP.V5.Stage1.MixedCarrierWaist
