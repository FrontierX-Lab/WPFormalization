import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairClassInvariance
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairKernel
import Papers.WP.Proof.Local.SupportConjugation.Axes
import Papers.WP.Proof.Local.RootClosed.Cyclic
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairCoreKernel
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairCoreReadout
import Papers.WP.Proof.Local.NativeCoreDeck.Axes
import Papers.WP.Proof.Local.JointSupport.Comparison

/-! Read the actual complete quotient's primitive pairs from its Borel
deck representatives. This is a pointwise equality of physical catalogues. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

universe u v

namespace WP.V5.NSSecond

open Set MeasureTheory
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BasedCarrier WP.V5.Local.SupportConjugation WP.V5.Local.RootClosed
open WP.V5.Local.SamplingCounting WP.V5.Local.WordLines WP.V5.Local.FullWordCut
open WP.V5.Local.JointSupport WP.V5.Local.NativeCoreDeck
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ReindexedCut
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

private def reverseAxis {Γ : SurfaceGroup} (a : PSLAxis Γ) : PSLAxis Γ where
  deck := a.deck⁻¹
  axis := fun t => a.axis (-t)
  isometry := a.isometry.comp isometry_neg
  period := a.period
  period_pos := a.period_pos
  translates := by
    intro t
    change ((a.deck:PSL2)⁻¹) • a.axis (-t) = a.axis (-(t+a.period))
    apply (isometry_smul ℍ (a.deck:PSL2)).injective
    change (a.deck:PSL2) • ((a.deck:PSL2)⁻¹ • a.axis (-t)) = (a.deck:PSL2) • a.axis (-(t+a.period))
    rw [smul_inv_smul,a.translates]
    congr 1
    ring
  primitive b m hm he := by
    apply a.primitive b⁻¹ m hm
    rw [inv_pow,he,inv_inv]

/-- A canonical representative may reverse orientation, while preserving the physical period. -/
theorem exists_axis_of_related_deck {Γ : SurfaceGroup} (a : PSLAxis Γ) (b : Deck Γ)
    (h : pslConjugateOrInverse a.deck b) : ∃ c : PSLAxis Γ, c.deck = b ∧ c.period = a.period := by
  obtain ⟨d,hd|hd⟩ := h
  · exact ⟨conjugateAxis Γ d a,hd.symm,rfl⟩
  · exact ⟨conjugateAxis Γ d (reverseAxis a),hd.symm,rfl⟩

/-- The short-class test gives its actual primitive axial representative. -/
theorem exists_axis_of_native_short {Γ : SurfaceGroup} {a : PSL2}
    {T : ℝ} (ha : (Γ, a) ∈ nativeNonsimpleClassShort T) :
    ∃ b : PSLAxis Γ, (b.deck:PSL2) = a := by
  obtain ⟨hPrim,hAx,_⟩ := ha
  obtain ⟨f,hf,L,hL,hMove⟩ := hAx
  have hm := hPrim.1
  refine ⟨⟨⟨a,hm⟩,f,hf,L,hL,hMove,?_⟩,rfl⟩
  intro b m hm' he
  exact hPrim.2.2 b.val b.property m hm' (congrArg Subtype.val he)

variable (B : BorderedGeometry.{u, v}) (h : DeckRegularity B.surface)
local notation "Γ₀" => sourceGroup B.surface h

private def originalClassAxis (γ : B.curves.Primitive) : PSLAxis Γ₀ :=
  sourceCurveAxis B.surface B.curves h γ

private theorem originalClassAxis_code (γ : B.curves.Primitive) :
    ((originalClassAxis B h γ).deck:PSL2) = primitiveAxisCode B γ := rfl

private theorem originalClassAxis_related_injective {γ δ : B.curves.Primitive}
    (hr : pslConjugateOrInverse (originalClassAxis B h γ).deck (originalClassAxis B h δ).deck) :
    γ = δ := by
  have hh := (conjugacy_transport B.surface h _ _).mp hr
  change conjugateOrInverse
    (sourceDeckEquiv B.surface ((sourceDeckEquiv B.surface).symm (B.curves.representative γ).deck))
    (sourceDeckEquiv B.surface
      ((sourceDeckEquiv B.surface).symm (B.curves.representative δ).deck)) at hh
  rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply] at hh
  simpa only [B.curves.class_representative] using (B.curves.class_eq_iff _ _).mpr hh

private def originalRepresentative (γ : B.curves.Primitive) : Deck Γ₀ :=
  (exists_canonicalDeckRepresentative (originalClassAxis B h γ).deck).choose

private theorem originalRepresentative_spec (γ : B.curves.Primitive) :
    pslConjugateOrInverse (originalClassAxis B h γ).deck (originalRepresentative B h γ) ∧
      canonicalDeckRepresentative Γ₀ (originalRepresentative B h γ) :=
  (exists_canonicalDeckRepresentative (originalClassAxis B h γ).deck).choose_spec

private theorem originalRepresentative_injective :
    Function.Injective (originalRepresentative B h) := by
  intro γ δ he
  apply originalClassAxis_related_injective B h
  exact pslConjugate_trans (originalRepresentative_spec B h γ).1
    (pslConjugate_symm (he.symm ▸ (originalRepresentative_spec B h δ).1))

private theorem originalRepresentative_axis (γ : B.curves.Primitive) :
    ∃ b : PSLAxis Γ₀, b.deck = originalRepresentative B h γ ∧ b.period = B.curves.length γ :=
  exists_axis_of_related_deck (originalClassAxis B h γ) _ (originalRepresentative_spec B h γ).1

private theorem originalRepresentative_length (γ : B.curves.Primitive) :
    pslWaistLength (originalRepresentative B h γ) = B.curves.length γ := by
  obtain ⟨b,hb,hL⟩ := originalRepresentative_axis B h γ
  rw [←hb,←hL]
  exact pslWaistLength_eq_period _ _ b.isometry b.period b.period_pos b.translates

private theorem originalRepresentative_simple (γ : B.curves.Primitive) :
    hasSimpleWaistTrace Γ₀ (originalRepresentative B h γ) ↔ SimpleTrace B γ :=
  (hasSimpleWaistTrace_of_conjugateOrInverse (originalRepresentative_spec B h γ).1).trans
    (simpleTrace_iff_primitiveAxisCode B h γ).symm

private theorem originalRepresentative_short {T : ℝ}
    (γ : {g : B.curves.Primitive // ¬SimpleTrace B g})
    (hγ : γ ∈ nonsimpleCatalogue B T) :
    (Γ₀,(originalRepresentative B h γ.val : PSL2)) ∈ nativeNonsimpleClassShort T := by
  classical
  obtain ⟨b,hb,_⟩ := originalRepresentative_axis B h γ.val
  have hp := (native_primitive_iff_psl _ _).mp (axis_native_primitive _ b)
  have ha : IsAxial (b.deck:PSL2) := ⟨b.axis,b.isometry,b.period,b.period_pos,b.translates⟩
  refine ⟨hb ▸ hp,hb ▸ ha,fun hS => γ.property ((originalRepresentative_simple B h γ.val).mp hS),
    (originalRepresentative_spec B h γ.val).2,?_⟩
  rw [originalRepresentative_length]
  exact (B.curves.mem_short T _).mp (Finset.mem_subtype.mp hγ)

private theorem originalRepresentative_hits_of_exhaustive {T : ℝ}
    (hComplete : ∀ b : PSLAxis Γ₀, ∃ γ : B.curves.Primitive,
      pslConjugateOrInverse (originalClassAxis B h γ).deck b.deck)
    {a : PSL2} (ha : (Γ₀, a) ∈ nativeNonsimpleClassShort T) :
    ∃ γ ∈ nonsimpleCatalogue B T, (originalRepresentative B h γ.val : PSL2) = a := by
  classical
  obtain ⟨b,hb⟩ := exists_axis_of_native_short ha
  obtain ⟨γ,hRel⟩ := hComplete b
  have hCan : canonicalDeckRepresentative Γ₀ b.deck := hb ▸ ha.2.2.2.1
  have hSame := canonicalDeckRepresentative_unique (originalRepresentative B h γ) b.deck
    (pslConjugate_trans (pslConjugate_symm (originalRepresentative_spec B h γ).1) hRel)
    (originalRepresentative_spec B h γ).2 hCan
  have hN : ¬SimpleTrace B γ := by
    intro hSimple
    have hm := (originalRepresentative_simple B h γ).mpr hSimple
    rw [hSame,hb] at hm
    exact ha.2.2.1 hm
  have hLt : B.curves.length γ ≤ T := by
    rw [←originalRepresentative_length B h γ,hSame,hb]
    exact ha.2.2.2.2
  exact ⟨⟨γ,hN⟩,Finset.mem_subtype.mpr ((B.curves.mem_short T _).mpr hLt),hSame ▸ hb⟩

private theorem originalRepresentative_hits {T : ℝ} (hc : B.surface.domain = univ)
    {a : PSL2} (ha : (Γ₀, a) ∈ nativeNonsimpleClassShort T) :
    ∃ γ ∈ nonsimpleCatalogue B T, (originalRepresentative B h γ.val : PSL2) = a :=
  originalRepresentative_hits_of_exhaustive B h (fun b => by
    obtain ⟨γ,hRel,_,_⟩ := sourceCurveAxis_complete B.surface hc B.curves h b
    exact ⟨γ,hRel⟩) ha

private theorem originalRepresentative_hits_core {T : ℝ}
    (hCore : B.surface.domain = CoreCover.coreDomain (sourceDeck B.surface))
    {a : PSL2} (ha : (Γ₀, a) ∈ nativeNonsimpleClassShort T) :
    ∃ γ ∈ nonsimpleCatalogue B T, (originalRepresentative B h γ.val : PSL2) = a :=
  originalRepresentative_hits_of_exhaustive B h (fun b => by
    obtain ⟨γ,hRel,_,_⟩ := core_sourceCurveAxis_complete B.surface B.curves h hCore b
    exact ⟨γ,hRel⟩) ha

private theorem originalRepresentative_intersect (γ δ : B.curves.Primitive) :
    pairAxesMeet Γ₀ (originalRepresentative B h γ) (originalRepresentative B h δ) ↔
      ¬Disjoint (B.curves.trace γ) (B.curves.trace δ) := by
  obtain ⟨a,ha,_⟩ := originalRepresentative_axis B h γ
  obtain ⟨b,hb,_⟩ := originalRepresentative_axis B h δ
  rw [←ha,←hb,pairAxesMeet_iff_pslAxisTrace,
    ←pslAxisTrace_eq_of_conjugateOrInverse (originalClassAxis B h γ) a
      (ha ▸ (originalRepresentative_spec B h γ).1),
    ←pslAxisTrace_eq_of_conjugateOrInverse (originalClassAxis B h δ) b
      (hb ▸ (originalRepresentative_spec B h δ).1),
    ←pairAxesMeet_iff_pslAxisTrace]
  exact (trace_nondisjoint_iff_pairAxesMeet B h γ δ).symm

private theorem subgroupCounting_eq_map_count (Γ : SurfaceGroup) :
    (Measure.count : Measure (Deck Γ)).map Subtype.val = subgroupCounting Γ.val := by
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,
    Measure.count_apply (hs.preimage measurable_subtype_coe),subgroupCounting_apply _ _ hs]
  congr 1
  exact Set.encard_congr
    { toFun := fun g => ⟨g.val.val,g.val.property,g.property⟩
      invFun := fun g => ⟨⟨g.val,g.property.1⟩,g.property.2⟩
      left_inv := by rintro ⟨⟨g,hg⟩,ht⟩; rfl
      right_inv := by rintro ⟨g,hg,ht⟩; rfl }

/-- The same original deck counting integral read on its closed deck subtype. -/
theorem subgroupCounting_lintegral_eq_tsum (Γ : SurfaceGroup) (f : PSL2 → ℝ≥0∞) :
    (∫⁻ a, f a ∂subgroupCounting Γ.val) = ∑' a : Deck Γ, f (a : PSL2) := by
  have h : MeasurableEmbedding (Subtype.val : Deck Γ → PSL2) :=
    MeasurableEmbedding.subtype_coe Γ.val.closedGroup.isClosed'.measurableSet
  rw [← subgroupCounting_eq_map_count Γ,h.lintegral_map,lintegral_count]

private theorem subgroupCounting_lintegral_eq_tsum_of_measurable (Γ : SurfaceGroup)
    (f : PSL2 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a ∂subgroupCounting Γ.val) = ∑' a : Deck Γ, f (a : PSL2) := by
  rw [← subgroupCounting_eq_map_count Γ,lintegral_map hf measurable_subtype_coe,lintegral_count]

private theorem nativeIntersectingPairIntegral_as_tsum (Γ : SurfaceGroup) (T : ℝ)
    (F : ((SurfaceGroup × PSL2) × PSL2) → ℝ≥0∞) (hF : Measurable F) :
    nativeIntersectingPairIntegral T F Γ =
      ∑' a : Deck Γ, ∑' b : Deck Γ,
        (nativeIntersectingClassPairs T).indicator F ((Γ,(a:PSL2)),(b:PSL2)) := by
  have hm := hF.indicator (measurableSet_nativeIntersectingClassPairs T)
  have hmInner := hm.lintegral_kernel_prod_right' (κ :=
    ProbabilityTheory.Kernel.comap subgroupCountingKernel
      (Prod.fst : SurfaceGroup × PSL2 → SurfaceGroup) measurable_fst)
  have hInner : Measurable (fun a : PSL2 =>
      ∫⁻ b, (nativeIntersectingClassPairs T).indicator F ((Γ,a),b) ∂subgroupCounting Γ.val) :=
    hmInner.comp measurable_prodMk_left
  unfold nativeIntersectingPairIntegral
  rw [subgroupCounting_lintegral_eq_tsum_of_measurable Γ _ hInner]
  apply tsum_congr
  intro a
  exact subgroupCounting_lintegral_eq_tsum_of_measurable _ _ (hm.comp measurable_prodMk_left)


set_option maxHeartbeats 1000000 in
-- Identifying the native sums with a finite physical catalogue uses dependent subtype rewrites.
/-- Read the Borel integral as the literal physical finite pair sum. -/
theorem nativeIntersectingPairIntegral_eq_original (hc : B.surface.domain = univ) (T : ℝ)
    (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    nativeIntersectingPairIntegral T
      (fun p => F (pslWaistLength p.1.2,pslWaistLength p.2)) Γ₀ =
      ∑ p ∈ pairCatalogue B T, F (B.curves.length p.val.1.val,B.curves.length p.val.2.val) := by
  classical
  let r := fun γ : {g : B.curves.Primitive // ¬SimpleTrace B g} => originalRepresentative B h γ.val
  let S := (nonsimpleCatalogue B T).image r
  have hS (a : Deck Γ₀) : (Γ₀,(a:PSL2)) ∈ nativeNonsimpleClassShort T ↔ a ∈ S := by
    constructor
    · intro ha
      obtain ⟨γ,hγ,hEq⟩ := originalRepresentative_hits B h hc ha
      exact Finset.mem_image.mpr ⟨γ,hγ,Subtype.ext hEq⟩
    · rintro ha
      obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp ha
      exact originalRepresentative_short B h γ hγ
  let f := fun p : (SurfaceGroup × PSL2) × PSL2 => F (pslWaistLength p.1.2,pslWaistLength p.2)
  have hf : Measurable f := hF.comp ((measurable_pslWaistLength.comp measurable_fst.snd).prodMk
    (measurable_pslWaistLength.comp measurable_snd))
  let w (a b : Deck Γ₀) := (nativeIntersectingClassPairs T).indicator f ((Γ₀,(a:PSL2)),(b:PSL2))
  have hOff (a b : Deck Γ₀) (hoff : a ∉ S ∨ b ∉ S) : w a b = 0 := by
    apply Set.indicator_of_notMem
    rintro ⟨ha,hb,_⟩
    exact hoff.elim (fun h => h ((hS a).mp ha)) (fun h => h ((hS b).mp hb))
  have hInner (a : Deck Γ₀) : ∑' b, w a b = ∑ b ∈ S, w a b :=
    tsum_eq_sum fun b hb => hOff a b (Or.inr hb)
  have hOuter (a : Deck Γ₀) (ha : a ∉ S) : ∑' b, w a b = 0 := by
    simp only [hOff a _ (Or.inl ha),tsum_zero]
  rw [nativeIntersectingPairIntegral_as_tsum Γ₀ T f hf]
  change (∑' a, ∑' b, w a b) = _
  rw [tsum_eq_sum hOuter]
  simp_rw [hInner]
  have hr : Function.Injective r :=
    fun _ _ he => Subtype.ext (originalRepresentative_injective B h he)
  simp only [S,Finset.sum_image hr.injOn]
  rw [← Finset.sum_product _ _ (fun p :
    {g : B.curves.Primitive // ¬SimpleTrace B g} × {g : B.curves.Primitive // ¬SimpleTrace B g} =>
      w (r p.1) (r p.2))]
  rw [← Finset.product_eq_sprod]
  let v (p : {g : B.curves.Primitive // ¬SimpleTrace B g} ×
      {g : B.curves.Primitive // ¬SimpleTrace B g}) :=
    F (B.curves.length p.1.val,B.curves.length p.2.val)
  change _ = ∑ p ∈ ((nonsimpleCatalogue B T).product (nonsimpleCatalogue B T)).subtype
    (fun p => ¬Disjoint (B.curves.trace p.1.val) (B.curves.trace p.2.val)), v p.val
  rw [Finset.sum_subtype_eq_sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp₀,hp₁⟩ := Finset.mem_product.mp hp
  have ha := originalRepresentative_short B h p.1 hp₀
  have hb := originalRepresentative_short B h p.2 hp₁
  have hEvent : ((Γ₀,(r p.1:PSL2)),(r p.2:PSL2)) ∈ nativeIntersectingClassPairs T ↔
      ¬Disjoint (B.curves.trace p.1.val) (B.curves.trace p.2.val) := by
    change _ ∧ _ ∧ pairAxesMeet Γ₀ (r p.1) (r p.2) ↔ _
    rw [and_iff_right ha,and_iff_right hb]
    exact originalRepresentative_intersect B h p.1.val p.2.val
  by_cases hP : ¬Disjoint (B.curves.trace p.1.val) (B.curves.trace p.2.val)
  · have hmem := hEvent.mpr hP
    simp only [hP, not_false_eq_true, ite_true, w, Set.indicator_of_mem hmem, f, r, v,
      originalRepresentative_length]
  · simp only [hP,ite_false,w,Set.indicator_of_notMem (fun hm => hP (hEvent.mp hm))]

set_option maxHeartbeats 1000000 in
-- Conjugacy and filling are read on the same dependent two-axis family.
open Classical in
private theorem originalRepresentative_full_core
    (hCore : B.surface.domain = CoreCover.coreDomain (sourceDeck B.surface))
    (a b : B.curves.Primitive) :
    componentCoreFull Γ₀
      (exactAxisWords (Fin.cons (originalRepresentative B h a : PSL2)
        (fun _ : Fin 1 => (originalRepresentative B h b : PSL2)))) ↔
    graphHullFillsDomain B.surface (carrier B ({a,b} : Finset B.curves.Primitive)) := by
  let c : Fin 2 → B.curves.Primitive := Fin.cons a (fun _ => b)
  have hSet : Finset.univ.image c = {a,b} := by
    ext γ
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl hi.symm
      · exact Or.inr hi.symm
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  have hActual (i : Fin 2) : IsAxial ((originalClassAxis B h (c i)).deck : PSL2) := by
    let x := originalClassAxis B h (c i)
    exact ⟨x.axis,x.isometry,x.period,x.period_pos,x.translates⟩
  have hCanon (i : Fin 2) : IsAxial (originalRepresentative B h (c i) : PSL2) := by
    obtain ⟨x,hx,_⟩ := originalRepresentative_axis B h (c i)
    rw [← hx]
    exact ⟨x.axis,x.isometry,x.period,x.period_pos,x.translates⟩
  have hClass := componentCoreFull_exactAxes_of_class Γ₀
    (fun i : Fin 2 => (originalClassAxis B h (c i)).deck)
    (fun i => originalRepresentative B h (c i))
    hActual hCanon (fun i => (originalRepresentative_spec B h (c i)).1)
  have hVec : (fun i : Fin 2 => (originalRepresentative B h (c i) : PSL2)) =
      Fin.cons (originalRepresentative B h a : PSL2)
        (fun _ => (originalRepresentative B h b : PSL2)) := by
    funext i
    fin_cases i <;> rfl
  rw [hVec] at hClass
  have hGraph := graphHullFillsDomain_iff_exactAxisWords B h hCore c
  rw [hSet] at hGraph
  exact hClass.trans hGraph.symm

set_option maxHeartbeats 1000000 in
-- The canonical pair kernel and finite sum share several nested dependent rewrites.
open Classical in
/-- The full-core pair kernel on a genuine cut quotient is the literal
finite ordered primitive catalogue of that same intrinsic surface. -/
theorem nativeFullCorePairIntegral_eq_original_bordered
    (hCore : B.surface.domain = CoreCover.coreDomain (sourceDeck B.surface))
    (hi : (interior B.surface.domain).Nonempty) (T : ℝ) (F : ℝ × ℝ → ℝ≥0∞) :
    nativeFullCorePairIntegral T (fun p => F (pslWaistLength p.1.2,pslWaistLength p.2))
      (sourceCoreGroup B.surface h hCore hi) =
      ∑ p ∈ pairCatalogue B T,
        if graphHullFillsDomain B.surface
          (carrier B ({p.val.1.val,p.val.2.val} : Finset B.curves.Primitive))
        then F (B.curves.length p.val.1.val,B.curves.length p.val.2.val) else 0 := by
  classical
  let Γ := sourceCoreGroup B.surface h hCore hi
  let r := fun γ : {g : B.curves.Primitive // ¬SimpleTrace B g} => originalRepresentative B h γ.val
  let S := (nonsimpleCatalogue B T).image r
  have hS (a : Deck Γ₀) : (Γ₀,(a:PSL2)) ∈ nativeNonsimpleClassShort T ↔ a ∈ S := by
    constructor
    · intro ha
      obtain ⟨γ,hγ,hEq⟩ := originalRepresentative_hits_core B h hCore ha
      exact Finset.mem_image.mpr ⟨γ,hγ,Subtype.ext hEq⟩
    · intro ha
      obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp ha
      exact originalRepresentative_short B h γ hγ
  let f (p : (CoreGroup × PSL2) × PSL2) := F (pslWaistLength p.1.2,pslWaistLength p.2)
  let w (a b : PSL2) := (nativeFullCorePairs T).indicator f ((Γ,a),b)
  have hOff (a b : Deck Γ₀) (hoff : a ∉ S ∨ b ∉ S) : w a b = 0 := by
    apply Set.indicator_of_notMem
    rintro ⟨⟨ha,hb,_⟩,_⟩
    exact hoff.elim (fun h => h ((hS a).mp ha)) (fun h => h ((hS b).mp hb))
  have hInner (a : Deck Γ₀) : ∑' b : Deck Γ₀, w a b = ∑ b ∈ S, w a b :=
    tsum_eq_sum fun b hb => hOff a b (Or.inr hb)
  have hOuter (a : Deck Γ₀) (ha : a ∉ S) : ∑' b : Deck Γ₀, w a b = 0 := by
    simp only [hOff a _ (Or.inl ha),tsum_zero]
  change (∫⁻ a, ∫⁻ b, w a b ∂subgroupCounting (Γ₀).val ∂subgroupCounting (Γ₀).val) = _
  rw [subgroupCounting_lintegral_eq_tsum Γ₀]
  simp_rw [subgroupCounting_lintegral_eq_tsum Γ₀]
  rw [tsum_eq_sum hOuter]
  simp_rw [hInner]
  have hr : Function.Injective r :=
    fun _ _ he => Subtype.ext (originalRepresentative_injective B h he)
  simp only [S,Finset.sum_image hr.injOn]
  rw [← Finset.sum_product _ _ (fun p :
    {g : B.curves.Primitive // ¬SimpleTrace B g} × {g : B.curves.Primitive // ¬SimpleTrace B g} =>
      w (r p.1) (r p.2))]
  rw [← Finset.product_eq_sprod]
  let v (p : {g : B.curves.Primitive // ¬SimpleTrace B g} ×
      {g : B.curves.Primitive // ¬SimpleTrace B g}) :=
    if graphHullFillsDomain B.surface (carrier B ({p.1.val,p.2.val} : Finset B.curves.Primitive))
    then F (B.curves.length p.1.val,B.curves.length p.2.val) else 0
  change _ = ∑ p ∈ ((nonsimpleCatalogue B T).product (nonsimpleCatalogue B T)).subtype
    (fun p => ¬Disjoint (B.curves.trace p.1.val) (B.curves.trace p.2.val)), v p.val
  rw [Finset.sum_subtype_eq_sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp₀,hp₁⟩ := Finset.mem_product.mp hp
  have ha := originalRepresentative_short B h p.1 hp₀
  have hb := originalRepresentative_short B h p.2 hp₁
  have hEvent : ((Γ,(r p.1 : PSL2)),(r p.2 : PSL2)) ∈ nativeFullCorePairs T ↔
      ¬Disjoint (B.curves.trace p.1.val) (B.curves.trace p.2.val) ∧
        graphHullFillsDomain B.surface
          (carrier B ({p.1.val, p.2.val} : Finset B.curves.Primitive)) := by
    change (((Γ₀,(r p.1 : PSL2)) ∈ nativeNonsimpleClassShort T) ∧
      ((Γ₀,(r p.2 : PSL2)) ∈ nativeNonsimpleClassShort T) ∧ pairAxesMeet Γ₀ (r p.1) (r p.2)) ∧
      componentCoreFull Γ₀
        (exactAxisWords (Fin.cons (r p.1 : PSL2) (fun _ : Fin 1 => (r p.2 : PSL2)))) ↔ _
    rw [and_iff_right ha,and_iff_right hb]
    exact and_congr (originalRepresentative_intersect B h p.1.val p.2.val)
      (originalRepresentative_full_core B h hCore p.1.val p.2.val)
  by_cases hMeet : ¬Disjoint (B.curves.trace p.1.val) (B.curves.trace p.2.val)
  · by_cases hFull : graphHullFillsDomain B.surface
      (carrier B ({p.1.val, p.2.val} : Finset B.curves.Primitive))
    · have hmem := hEvent.mpr ⟨hMeet,hFull⟩
      simp only [hMeet, not_false_eq_true, ite_true, w, Set.indicator_of_mem hmem,
        f, r, v, hFull, originalRepresentative_length]
    · simp only [hMeet, not_false_eq_true, ite_true, w,
        Set.indicator_of_notMem (fun hm => hFull (hEvent.mp hm).2), v, hFull, ite_false]
  · simp only [hMeet,ite_false,w,Set.indicator_of_notMem (fun hm => hMeet (hEvent.mp hm).1)]

end WP.V5.NSSecond
