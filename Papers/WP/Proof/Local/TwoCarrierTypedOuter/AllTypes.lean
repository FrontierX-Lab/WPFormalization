import Papers.WP.Proof.Local.TwoCarrierTypedOuter.Source
import Papers.WP.Proof.Local.TwoCarrierSignedSpatial.Expectation
import Papers.WP.Proof.Local.TwoCarrierPhysicalTypeEvent.Classification

/-! The original ordered two-carrier unfolding after summing the physical types. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.Stage1.PairTypedOuter
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.SupportConjugation WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.BoundedCodes
open WP.V5.ActualCutFibres WP.V5.GenuineChildCut WP.V5.SourceSlotRealization WP.V5.SourceUnbox
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PairTypedSigned WP.V5.Stage1.PairTypedWP
open WP.V5.Stage1.PairTypeEvent WP.V5.Stage1.PairSigned WP.V5.Stage1.GlobalPairWP
open WP.Geometry.HyperbolicCusps

/-- Two slot counts and the ordered genus and cusp signatures. -/
abbrev OrderedPairType := ℕ × ℕ × (Fin 2 → ℕ) × (Fin 2 → ℕ)

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {SB : SourceBundle A hcA}

/-- The actual source disjoint mass is exhausted once by the ordered
physical types, including original pairs whose carrier boundaries share an edge. -/
theorem original_disjoint_pair_all_types {g n : ℕ} (hs : WP.Stable g n)
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (R S : ℝ) (j k : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (q : (Fin k → PSL2) → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) :
    (∑' t : OrderedPairType, originalTypedPairSum (SB := SB) A hcA β hs
      t.1 t.2.1 t.2.2.1 t.2.2.2 R S j k f q X) =
      originalDisjointPairSum (SB := SB) A hcA hs R S j k f q X := by
  simp_rw [original_typed_NN_eq_mass A hcA β hs]
  let B := A.model g n X
  let hc := hcA g n X
  let h := SB.regularity g n hs X
  let l := chosenSourceLift B.surface
  let SP := FinitePrimitive.originalSupportingPieces B hc l
  exact (physical_ordered_type_partition B hc l (β X) SP SP
    (fun yz => physicalCarrierFibre B hc h SP R j f yz.1 *
      physicalCarrierFibre B hc h SP S k q yz.2)).trans
    (physical_pair_mass_eq_double B hc h SP R S j k f q)

variable (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (T : MulticurveTopology.{u,v,w,z} G H) (g n : ℕ) (hs : WP.Stable g n)
  (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
  (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)

include W0 S0 T h11 h20 hR hS in
/-- The actual WP integral commutes with the exhaustive nonnegative
ordered-type decomposition on the same source surface. -/
theorem original_disjoint_pair_all_types_lintegral
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k → PSL2) → ℝ≥0∞) (hq : Measurable q) :
    let β := sourceCuspEquiv W0 g n hs
    (∫⁻ X, originalDisjointPairSum (SB := SB) A hcA hs R S j k f q X ∂wpProbability G g n) =
      ∑' t : OrderedPairType, ∫⁻ X, originalTypedPairSum (SB := SB) A hcA β hs
        t.1 t.2.1 t.2.2.1 t.2.2.2 R S j k f q X ∂wpProbability G g n := by
  intro β
  have hM (t : OrderedPairType) := (original_typed_pair_wp_formula A T hcA β hs W0 S0
    t.1 t.2.1 t.2.2.1 t.2.2.2 (fun X i => sourceCuspEquiv_labels W0 g n hs X i) h11 h20 R S hR hS j k f hf q hq).1
  simp_rw [← original_disjoint_pair_all_types (SB := SB) hs β R S j k f q]
  exact lintegral_tsum (fun t => (hM t).aemeasurable)

include W0 S0 T h11 h20 hR hS hj hk in
/-- Signed ordered physical type expectations are absolutely summable.
Their exact sum is the original full disjoint empirical pair expectation. -/
theorem original_signed_disjoint_all_type_expectations
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    let β := sourceCuspEquiv W0 g n hs
    let J (t : OrderedPairType) := ∫ X, originalTypedSignedPairSum (SB := SB) A hcA β hs
      t.1 t.2.1 t.2.2.1 t.2.2.2 R S j k (extendWindowTest f.val) (extendWindowTest q.val) X
      ∂wpProbability G g n
    let I := originalSignedDisjointPairSum (SB := SB) A hcA hs R S j k
      (extendWindowTest f.val) (extendWindowTest q.val)
    Integrable I (wpProbability G g n) ∧ Summable J ∧ (∫ X,I X ∂wpProbability G g n) = ∑'t,J t := by
  intro β J I
  let U (b : Bool) (x : Fin j → PSL2) := ENNReal.ofReal
    (if b then extendWindowTest f.val x else -extendWindowTest f.val x)
  let V (b : Bool) (x : Fin k → PSL2) := ENNReal.ofReal
    (if b then extendWindowTest q.val x else -extendWindowTest q.val x)
  let NN (b d : Bool) (t : OrderedPairType) := ∫⁻ X, originalTypedPairSum (SB := SB) A hcA β hs
    t.1 t.2.1 t.2.2.1 t.2.2.2 R S j k (U b) (V d) X ∂wpProbability G g n
  let NAll (b d : Bool) := ∫⁻ X, originalDisjointPairSum (SB := SB) A hcA hs R S j k
    (U b) (V d) X ∂wpProbability G g n
  have hU (b : Bool) : Measurable (U b) := by
    cases b
    · exact (measurable_extendWindowTest f.val f.property.1).neg.ennreal_ofReal
    · exact (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
  have hV (b : Bool) : Measurable (V b) := by
    cases b
    · exact (measurable_extendWindowTest q.val q.property.1).neg.ennreal_ofReal
    · exact (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal
  obtain ⟨C,hC,hf⟩ := f.property.2
  obtain ⟨D,hD,hq⟩ := q.property.2
  have hUB (b : Bool) (x) : U b x ≤ ENNReal.ofReal C := by
    have he : |extendWindowTest f.val x| ≤ C := by
      simpa only [Real.norm_eq_abs] using extendWindowTest_bound f.val C hC hf x
    cases b
    · exact ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans he)
    · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans he)
  have hVB (b : Bool) (x) : V b x ≤ ENNReal.ofReal D := by
    have he : |extendWindowTest q.val x| ≤ D := by
      simpa only [Real.norm_eq_abs] using extendWindowTest_bound q.val D hD hq x
    cases b
    · exact ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans he)
    · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans he)
  have hSum (b d : Bool) : NAll b d = ∑' t, NN b d t :=
    original_disjoint_pair_all_types_lintegral W0 S0 T g n hs h11 h20 R S hR hS j k
      (U b) (hU b) (V d) (hV d)
  have hFinite (b d : Bool) : (∑' t, NN b d t) ≠ ⊤ := hSum b d ▸
    original_pair_WP_NN_finite (SB := SB) g n hs R S hR hS j k hj hk (U b) (hU b) (V d) (hV d)
      (ENNReal.ofReal C) (ENNReal.ofReal D) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (hUB b) (hVB d)
  have hSums (b d : Bool) : Summable (fun t => (NN b d t).toReal) := ENNReal.summable_toReal (hFinite b d)
  have hConvert (b d : Bool) : (NAll b d).toReal = ∑' t, (NN b d t).toReal := by
    rw [hSum b d,ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (hFinite b d))]
  have hTyped : J = fun t => (NN true true t).toReal - (NN true false t).toReal -
      (NN false true t).toReal + (NN false false t).toReal := by
    funext t
    exact (original_typed_signed_expectation_parts W0 S0 T g n hs β (fun X i => sourceCuspEquiv_labels W0 g n hs X i)
      t.1 t.2.1 t.2.2.1 t.2.2.2 h11 h20 R S hR hS j k hj hk f q).2
  have hActual := original_signed_pair_expectation_parts W0 S0 T g n hs h11 h20 R S hR hS j k hj hk f q
  refine ⟨hActual.1,?_,?_⟩
  · rw [hTyped]
    exact (((hSums true true).sub (hSums true false)).sub (hSums false true)).add (hSums false false)
  · calc
      _ = (NAll true true).toReal - (NAll true false).toReal -
          (NAll false true).toReal + (NAll false false).toReal := hActual.2
      _ = _ := by
        rw [hTyped,hConvert true true,hConvert true false,hConvert false true,hConvert false false]
        symm
        rw [(((hSums true true).sub (hSums true false)).sub (hSums false true)).tsum_add (hSums false false),
          ((hSums true true).sub (hSums true false)).tsum_sub (hSums false true),
          (hSums true true).tsum_sub (hSums true false)]

omit T g n hs h11 h20 R S hR hS j k hj hk in
/-- The printed nested two-carrier unfolding for the original entire
signed pair statistic, with an absolutely convergent sum of ordered types.
The same actual fibre family works for every type and both observables. -/
theorem exists_actual_global_nested_signed_pair_unfolding :
    ∃ F : FibreFamily G,
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho)) =
          signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀ (_T : MulticurveTopology.{u,v,w,z} G H) (g n : ℕ) (hs : WP.Stable g n)
        (_h11 : (g,n) ≠ (1,1)) (_h20 : (g,n) ≠ (2,0))
        (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
        (f : BorelWindowTest R j) (q : BorelWindowTest S k),
        let I := originalSignedDisjointPairSum (SB := SB) A hcA hs R S j k
          (extendWindowTest f.val) (extendWindowTest q.val)
        let term (t : OrderedPairType) := nestedPrintedIntegral F g n t.1 t.2.1 t.2.2.1 t.2.2.2
          R S hR hS j k hj hk f q
        Integrable I (wpProbability G g n) ∧ Summable term ∧
          (∫ X,I X ∂wpProbability G g n) = ∑'t,term t := by
  obtain ⟨F,hF,hFixed⟩ := exists_actual_fixed_types_nested_signed_probability W0 S0
  refine ⟨F,hF,?_⟩
  intro T g n hs h11 h20 R S hR hS j k hj hk f q I term
  obtain ⟨hI,hSums,hTotal⟩ := original_signed_disjoint_all_type_expectations W0 S0 T g n hs h11 h20
    R S hR hS j k hj hk f q
  have he (t : OrderedPairType) := (hFixed T g n hs h11 h20 t.1 t.2.1 t.2.2.1 t.2.2.2
    R S hR hS j k hj hk f q).2.2.2.2
  exact ⟨hI,hSums.congr he,hTotal.trans (tsum_congr he)⟩

include W0 S0 T h11 h20 hR hS hj hk in
/-- The same full and ordered-type integrals on the original supporting pieces. -/
theorem original_signed_disjoint_all_type_expectations_with_support :
    ∃ support : ∀ X : G.Moduli g n (fun _ => 0),
      SupportingPieceClassics (A.model g n X) (hcA g n X),
      ∀ (f : BorelWindowTest R j) (q : BorelWindowTest S k),
        let J (t : OrderedPairType) := ∫ X,
          physicalTypedSignedPairSum (A.model g n X) (hcA g n X) (SB.regularity g n hs X)
            (chosenWPLift W0 g n hs X) (sourceCuspEquivAtWPLift W0 g n hs X) (support X)
            t.1 t.2.1 t.2.2.1 t.2.2.2 R S j k (extendWindowTest f.val) (extendWindowTest q.val)
          ∂wpProbability G g n
        let I := fun X => physicalSignedPairSum (A.model g n X) (hcA g n X)
          (SB.regularity g n hs X) (support X) R S j k (extendWindowTest f.val) (extendWindowTest q.val)
        Integrable I (wpProbability G g n) ∧ Summable J ∧
          (∫ X, I X ∂wpProbability G g n) = ∑' t, J t :=
  ⟨(fun X => FinitePrimitive.originalSupportingPieces (A.model g n X) (hcA g n X)
      (chosenSourceLift (A.model g n X).surface)),
    original_signed_disjoint_all_type_expectations W0 S0 T g n hs h11 h20 R S hR hS j k hj hk⟩

omit T g n hs h11 h20 R S hR hS j k hj hk in
/-- The original two-carrier unfolding with its actual supporting pieces supplied by the proof. -/
theorem exists_actual_global_nested_signed_pair_unfolding_with_support :
    ∃ (support : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)),
        SupportingPieceClassics (A.model g n X) (hcA g n X)) (F : FibreFamily G),
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho)) =
          signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀ (_T : MulticurveTopology.{u,v,w,z} G H) (g n : ℕ) (hs : WP.Stable g n)
        (_h11 : (g,n) ≠ (1,1)) (_h20 : (g,n) ≠ (2,0))
        (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
        (f : BorelWindowTest R j) (q : BorelWindowTest S k),
        let I := fun X => physicalSignedPairSum (A.model g n X) (hcA g n X)
          (SB.regularity g n hs X) (support g n X) R S j k
          (extendWindowTest f.val) (extendWindowTest q.val)
        let term (t : OrderedPairType) := nestedPrintedIntegral F g n t.1 t.2.1 t.2.2.1 t.2.2.2
          R S hR hS j k hj hk f q
        Integrable I (wpProbability G g n) ∧ Summable term ∧
          (∫ X,I X ∂wpProbability G g n) = ∑'t,term t := by
  obtain ⟨F, hRep, hFormula⟩ := exists_actual_global_nested_signed_pair_unfolding.{u,v,w,z} W0 S0
  exact ⟨(fun g n X => FinitePrimitive.originalSupportingPieces (A.model g n X) (hcA g n X)
    (chosenSourceLift (A.model g n X).surface)), F, hRep, hFormula⟩

end WP.V5.Stage1.PairTypedOuter
