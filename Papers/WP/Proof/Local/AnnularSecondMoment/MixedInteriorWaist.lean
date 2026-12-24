import Papers.WP.Proof.Local.AnnularSecondMoment.MixedBoundaryWaist
import Papers.WP.Proof.Local.ClusterHulls.ForeignTraces
import Papers.WP.Proof.Local.JointPerimeter.Catalogue
import Papers.WP.Proof.Geometry.IntersectingSimplePairRemainder.Neighbors

/-! Interior overlaps of a short original annular waist and a contributing
nonannular carrier. One short filling graph of the latter suffices to
count every possible overlapping waist on the physical surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000

universe u v w
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FixedTuple
open WP.V5.Local.SupportEvent WP.V5.Local.SupportConjugation WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.WordClusters WP.V5.Local.FilledComponent
open WP.V5.Local.ClusterHulls WP.V5.Local.FunnelConfinement
open WP.V5.JointPerimeter WP.V5.BoundedCodes WP.V5.Stage1.IntersectingPairs
open WP.V5.OuterSigned WP.V5.Stage1.NonannularPairPartition WP.V5.Stage1.CoherentLift
open WP.V5.Local.TupleIntegral WP.V5.Local.AnnularVariance WP.V5.AnnularMean WP.V5.RawFibre

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)

/-- A nonzero physical carrier fibre gives an actual short filling
cluster of that same carrier. The bounds come from one contributing
rooted tuple, which can be chosen separately for each carrier. -/
theorem physical_nonzero_carrier_has_short_filling_graph
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
    (Y : CarrierImage B hc SP) (hF : physicalCarrierFibre B hc h SP R j f Y ≠ 0) :
    ∃ s : Finset B.curves.Primitive, ∃ Q : SupportingPieceData B s,
      Y.val = Q.piece.point '' intrinsicInterior Q.piece.model ∧
      s.card ≤ 2*j+(2*j)^2 ∧
      ∀ γ ∈ s, B.curves.length γ ≤ 2*R*(2*(j:ℝ)+(2*(j:ℝ))^2) := by
  let Γ := sourceGroup B.surface h
  let U := ambientPhysicalTupleSubset B hc h SP Y.val j
  have hw : ∃ (x : PSL2) (a : PrimitiveDeckTuple Γ j), a ∈ U ∧ x ∈ windowFrames Γ R j a := by
    by_contra! hn
    apply hF
    have hz (fr : FrameBundle Γ) : quotientTupleSum Γ R j U
        (ambientPhysicalTupleSubset_invariant B hc h SP Y.val j) f fr = 0 := by
      refine Quotient.inductionOn fr ?_
      intro x
      change tupleSum Γ R j U f x = 0
      unfold tupleSum
      apply ENNReal.tsum_eq_zero.mpr
      intro a
      by_cases ha : a ∈ U
      · simp only [ha,ite_true,indicator_of_notMem (hn x a ha)]
      · simp only [ha,ite_false]
    change (∫⁻ fr, quotientTupleSum Γ R j U
      (ambientPhysicalTupleSubset_invariant B hc h SP Y.val j) f fr ∂frameMeasure Γ) = 0
    simp_rw [hz]
    exact lintegral_zero
  obtain ⟨x,a,ha,hx⟩ := hw
  let A := fun i => (a.val i : PSL2)
  obtain ⟨D,hD⟩ : physicalWordSupport B hc h SP Y.val A := ha
  rw [filledImages_word_catalog] at hD
  obtain ⟨s,hY⟩ := hD
  let Q := clusterSupport B hc h (shortBasedWords A) D SP s.val s.property
  let F := clusterCurves B hc h (shortBasedWords A) D s.val
  refine ⟨F,Q,hY,?_,?_⟩
  · have hCatalogue : (closedWordCatalog B.surface hc h B.curves (shortBasedWords A) D).card ≤
        (shortBasedWords A).card := by
      unfold closedWordCatalog
      calc
        _ ≤ (Finset.univ : Finset (axialWords (shortBasedWords A))).card := Finset.card_image_le
        _ = (axialWords (shortBasedWords A)).card := by simp
        _ ≤ _ := Finset.card_le_card (Finset.filter_subset _ _)
    exact ((Finset.card_le_card (clusterCurves_subset_closedWordCatalog B hc h _ D s.val)).trans
      hCatalogue).trans (shortBasedWords_card_le A)
  · have hWindow (i : Fin j) : dist (x • UpperHalfPlane.I) (A i • (x • UpperHalfPlane.I)) ≤ R := by
      have hi : displacement (x⁻¹*A i*x) ≤ R := hx i
      rwa [← displacement_frame_basepoint] at hi
    have hLength := tuple_cluster_length_at_le B hc h A D (x • UpperHalfPlane.I) R hR hWindow s.val
    intro γ hγ
    exact (Finset.single_le_sum (f := B.curves.length)
      (fun δ _ => (B.curves.representative δ).period_pos.le) hγ).trans hLength

/-- The complete finite set of original simple waists intersecting the
open interior of the same carrier, in the prescribed closed length window. -/
def interiorWaists (L : ℝ) (Y : CarrierImage B hc SP) : Finset B.curves.Primitive :=
  (B.curves.short L).filter (fun γ => SimpleTrace B γ ∧ ¬Disjoint (B.curves.trace γ) Y.val)

/-- Short waists overlapping one such carrier are uniformly bounded.
The width of each carrier's actual funnel and its injectivity radius
play no role in the counting. -/
theorem uniform_physical_interior_waist_count
    (R L : ℝ) (hR : 0 ≤ R) (j : ℕ) :
    ∃ N : ℕ, ∀ (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
      (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
      (f : (Fin j → PSL2) → ℝ≥0∞) (Y : CarrierImage B hc SP),
      physicalCarrierFibre B hc h SP R j f Y ≠ 0 → (interiorWaists B hc SP L Y).card ≤ N := by
  let W := max L (2*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
  have hW : 0 ≤ W := le_max_of_le_right (by positivity)
  obtain ⟨K,hK⟩ := uniform_intersecting_neighbours.{u,v} W hW
  refine ⟨(2*j+(2*j)^2)*K,?_⟩
  intro B hc h SP f Y hF
  obtain ⟨s,Q,hY,hCard,hLen⟩ := physical_nonzero_carrier_has_short_filling_graph B hc h SP R hR j f Y hF
  let E := interiorWaists B hc SP L Y
  have hHit (a : E) : ∃ b : s, ¬Disjoint (B.curves.trace b.val) (B.curves.trace a.val) := by
    have hInt := (Finset.mem_filter.mp a.property).2.2
    rw [hY] at hInt
    by_contra! hNo
    apply hInt
    apply foreign_trace_avoids_support B hc s Q
    apply Set.disjoint_left.mpr
    rintro p hp hps
    obtain ⟨b,hb,hpb⟩ := mem_iUnion₂.mp hps
    exact Set.disjoint_left.mp (hNo ⟨b,hb⟩) hpb hp
  choose b hb using hHit
  let enc (a : E) : Σ v : s, Neighbor B.curves v.val W :=
    ⟨b a,⟨a.val,((B.curves.mem_short L a.val).mp (Finset.mem_filter.mp a.property).1).trans
        (le_max_left _ _),hb a⟩⟩
  have hEnc : Function.Injective enc := by
    intro a b he
    exact Subtype.ext (congrArg (fun x : Σ v : s, Neighbor B.curves v.val W => x.2.val) he)
  let (v : s) : Fintype (Neighbor B.curves v.val W) := Fintype.ofFinite _
  calc
    E.card = Fintype.card E := (Fintype.card_coe E).symm
    _ ≤ Fintype.card (Σ v : s, Neighbor B.curves v.val W) := Fintype.card_le_of_injective enc hEnc
    _ = ∑ v : s,Fintype.card (Neighbor B.curves v.val W) := Fintype.card_sigma
    _ ≤ ∑ _v : s,K := Finset.sum_le_sum (fun v _ => by
      rw [← Nat.card_eq_fintype_card]
      exact hK B.surface B.curves hc h v.val ((hLen v.val v.property).trans (le_max_right _ _)))
    _ = s.card*K := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hCard

/-- Actual interior-overlap fibres on the original surface, summed before
any WP or area normalization. -/
def physicalMixedInteriorWaistSum (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' Y : CarrierImage B hc SP, physicalCarrierFibre B hc h SP R j f Y *
    ∑ γ ∈ interiorWaists B hc SP L Y, q (B.curves.length γ)

/-- A uniform physical waist count at every contributing carrier bounds
the actual positive mixed interior mass. -/
theorem physical_mixed_interior_waist_le_source
    (R L : ℝ) (j : ℕ) (hj : 0 < j)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (q : ℝ → ℝ≥0∞) (J : ℝ≥0∞) (hJ : ∀ t, q t ≤ J)
    (N : ℕ) (hN : ∀ Y, physicalCarrierFibre B hc h SP R j f Y ≠ 0 →
      (interiorWaists B hc SP L Y).card ≤ N) :
    physicalMixedInteriorWaistSum B hc h SP R L j f q ≤
      (N : ℝ≥0∞)*J*sourceNN B hc h R j f := by
  rw [actual_sourceNN_eq_physical_carrier_sum B hc h SP R j hj f hf,← ENNReal.tsum_mul_left]
  unfold physicalMixedInteriorWaistSum
  apply ENNReal.tsum_le_tsum
  intro Y
  by_cases hz : physicalCarrierFibre B hc h SP R j f Y = 0
  · rw [hz,zero_mul,mul_zero]
  · have hSum : (∑ γ ∈ interiorWaists B hc SP L Y, q (B.curves.length γ)) ≤ (N : ℝ≥0∞)*J := by
      calc
        _ ≤ ∑ _ ∈ interiorWaists B hc SP L Y,J := Finset.sum_le_sum (fun γ _ => hJ _)
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul' (by exact_mod_cast hN Y hz) le_rfl
    exact (mul_le_mul' le_rfl hSum).trans_eq (mul_comm _ _)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA}

/-- Literal mixed interior overlap on a WP draw from the original family. -/
def originalPhysicalMixedInteriorWaistSum {g n : ℕ} (hs : WP.Stable g n)
    (R L : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  physicalMixedInteriorWaistSum B (hcA g n X) (SB.regularity g n hs X)
    (FinitePrimitive.originalSupportingPieces B (hcA g n X) l) R L j f q

/-- Mixed waist/carrier interior overlaps have expected absolute weight
at most a constant times genus, before the physical area normalization. -/
theorem original_physical_mixed_interior_waist_rate
    (R S : ℝ) (hR : 0 ≤ R) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (gs ns : ℕ → ℕ) (hst : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
      ∀ (f : BorelWindowTest R j) (q : BorelWindowTest S k) (K J : ℝ),
        0 ≤ K → 0 ≤ J → (∀ t, |f.val t| ≤ K) → (∀ t, |q.val t| ≤ J) →
        (∫⁻ X, originalPhysicalMixedInteriorWaistSum A hcA (SB:=SB) (hst m) R S j
          (fun a => ENNReal.ofReal (extendWindowTest f.val a))
          (fun L => ENNReal.ofReal |annularWeight S k q.val L|) X ∂wpProbability G (gs m) (ns m)) ≤
          ENNReal.ofReal (C*K*J*(gs m : ℝ)) := by
  obtain ⟨N,hN⟩ := uniform_physical_interior_waist_count.{u,w} R S hR j
  apply original_mixed_wp_mean_rate_of_pointwise A hcA (SB := SB)
    R S hR j k hk gs ns hst hg lam hlam hd N
  intro m f hf q J hJ X
  let B := A.model (gs m) (ns m) X
  let l := chosenSourceLift B.surface
  let SP := FinitePrimitive.originalSupportingPieces B (hcA (gs m) (ns m) X) l
  let reg := SB.regularity (gs m) (ns m) (hst m) X
  exact physical_mixed_interior_waist_le_source B (hcA (gs m) (ns m) X) reg SP R S j hj f hf q J hJ N
    (hN B (hcA (gs m) (ns m) X) reg SP f)

end WP.V5.Stage1.MixedCarrierWaist
