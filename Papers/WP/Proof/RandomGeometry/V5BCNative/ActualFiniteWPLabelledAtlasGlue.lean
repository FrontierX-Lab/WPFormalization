import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPLabelledCodeUniqueness
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! Gluing the original finite labelled WP charts uses their almost
everywhere cover and their actual restricted measure identities. A total
encoder may take any fixed value on the complementary null set. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory Set
open scoped ENNReal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC

open Common

private theorem measurable_encoder_of_disjoint_atlas {ι X Y : Type*} [Countable ι]
    [MeasurableSpace X] [MeasurableSpace Y] {U : ι → Type*} [∀ i, MeasurableSpace (U i)]
    (chart : ∀ i, U i → X) (code : ∀ i, U i → Y) (default : Y)
    (hChart : ∀ i, MeasurableEmbedding (chart i)) (hCode : ∀ i, Measurable (code i))
    (hDisjoint : Pairwise (Disjoint on fun i => range (chart i))) :
    ∃ encode : X → Y, Measurable encode ∧ ∀ i u, encode (chart i u) = code i u := by
  classical
  let V := ⋃ i, range (chart i)
  have hV : MeasurableSet V := MeasurableSet.iUnion fun i => (hChart i).measurableSet_range
  have hFind (x : X) (hx : x ∈ V) : ∃ i, ∃ u, chart i u = x :=
    mem_iUnion.mp hx
  let encode (x : X) : Y :=
    if hx : x ∈ V then code (hFind x hx).choose (hFind x hx).choose_spec.choose else default
  have hAgree (i : ι) (u : U i) : encode (chart i u) = code i u := by
    have hx : chart i u ∈ V := mem_iUnion.mpr ⟨i, mem_range_self u⟩
    dsimp only [encode]
    rw [dite_eq_left hx]
    have he := (hFind (chart i u) hx).choose_spec.choose_spec
    have hi : (hFind (chart i u) hx).choose = i := by
      by_contra hne
      exact disjoint_left.mp (hDisjoint hne) ⟨_,he⟩ (mem_range_self u)
    revert he
    generalize (hFind (chart i u) hx).choose_spec.choose = z
    generalize (hFind (chart i u) hx).choose = j at z hi ⊢
    subst j
    intro he
    rw [(hChart i).injective he]
  refine ⟨encode,fun T hT => ?_,hAgree⟩
  have hPre : encode ⁻¹' T =
      (⋃ i, chart i '' (code i ⁻¹' T)) ∪ (if default ∈ T then Vᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ V
    · obtain ⟨i,u,rfl⟩ := hFind x hx
      constructor
      · intro hm
        apply Or.inl
        refine mem_iUnion.mpr ⟨i,u,?_,rfl⟩
        change code i u ∈ T
        rwa [←hAgree i u]
      · rintro (hm | hm)
        · obtain ⟨j,v,hv,hvEq⟩ := mem_iUnion.mp hm
          change encode (chart i u) ∈ T
          rw [←hvEq,hAgree j v]
          exact hv
        · by_cases hD : default ∈ T
          · rw [ite_eq_left hD] at hm
            exact False.elim (hm hx)
          · simp [hD] at hm
    · have hFalse : x ∉ ⋃ i, chart i '' (code i ⁻¹' T) := by
        rintro hm
        obtain ⟨i,u,_,rfl⟩ := mem_iUnion.mp hm
        exact hx (mem_iUnion.mpr ⟨i,mem_range_self u⟩)
      by_cases hD : default ∈ T <;> simp [encode,hx,hFalse,hD]
  rw [hPre]
  exact (MeasurableSet.iUnion fun i => (hChart i).measurableSet_image.mpr (hCode i hT)).union
    (by
      split_ifs
      · exact hV.compl
      · exact MeasurableSet.empty)

variable {Ψ : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry Ψ}
  {H : WP.External.HyperbolicCurveGeometry G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N + 2)}

set_option maxHeartbeats 1000000 in
-- The chart match uses the exact physical type of the original WP source.
/-- A countable cover by actual labelled chart images, with the original
finite cell measures on those charts, gives the finite WP dictionary.
Disjointness in WP follows from the physical uniqueness of the code. -/
theorem exists_actual_finite_wp_dictionary_of_labelled_cover
    (W : ClassicalWPTypeSource B 0 (N + 2) hs) (F : ClassicalFiniteGeometrySource) (hN : 2 ≤ N)
    {ι : Type*} [Countable ι] {U : ι → Type*} [∀ i, MeasurableSpace (U i)]
    (chart : ∀ i, U i → G.Moduli 0 (N + 2) (fun _ => 0))
    (code : ∀ i, U i → FiniteTree × Equiv.Perm (Fin N))
    (μ : ∀ i, Measure (U i))
    (hChart : ∀ i, MeasurableEmbedding (chart i)) (hCode : ∀ i, Measurable (code i))
    (hCodeDisjoint : Pairwise (Disjoint on fun i => range (code i)))
    (hGeom : ∀ i u, ∃ t : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N},
      (code i u).1 = t.val.val ∧ ActualFiniteWPLabelledCodeGeometry W F (chart i u) t (code i u).2)
    (hCover : ∀ᵐ X ∂G.wpMeasure 0 (N + 2) (fun _ => 0), X ∈ ⋃ i, range (chart i))
    (hLocal : ∀ i, (G.wpMeasure 0 (N + 2) (fun _ => 0)).restrict (range (chart i)) =
      (μ i).map (chart i))
    (hCell : Measure.sum (fun i => (μ i).map (code i)) =
      labelledChartConstant N • labelledCellSum N) :
    Nonempty (ClassicalFiniteWPDictionary B N hs W F) := by
  have hDisjoint : Pairwise (Disjoint on fun i => range (chart i)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro X ⟨u,rfl⟩ ⟨v,hv⟩
    obtain ⟨t,ht,hT⟩ := hGeom i u
    obtain ⟨s,hs,hS⟩ := hGeom j v
    rw [hv] at hS
    obtain ⟨he,he'⟩ := actual_finite_wp_labelled_code_unique W F (chart i u) hN hT hS
    have hC : code i u = code j v := Prod.ext (ht.trans (he ▸ hs.symm)) he'
    exact disjoint_left.mp (hCodeDisjoint hij) (mem_range_self u) ⟨v,hC.symm⟩
  let default : FiniteTree × Equiv.Perm (Fin N) :=
    (⟨.nil, default⟩,1)
  obtain ⟨encode,hM,hEncode⟩ :=
    measurable_encoder_of_disjoint_atlas chart code default hChart hCode hDisjoint
  refine ⟨⟨encode,hM,?_,?_⟩⟩
  · filter_upwards [hCover] with X hx
    obtain ⟨i,u,rfl⟩ := mem_iUnion.mp hx
    rw [hEncode i u]
    obtain ⟨t,ht,hT⟩ := hGeom i u
    have hTree : (code i u).1 = t.val.val := ht
    -- The permutation stays at the same finite size while the tree is rewritten.
    generalize (code i u).1 = tree at hTree ⊢
    subst tree
    refine ⟨t.val.property,t.property,?_⟩
    obtain ⟨a,ha,hLabels⟩ := hT
    refine ⟨a,?_,fun j => ?_⟩
    · intro g
      change g ∈ Deck (B.group 0 (N + 2) hs (chart i u)) ↔
        MulAut.conj a g ∈ Deck (actualGroup (F.realize t.val).geometry.atlas
          (F.realize t.val).geometry.holonomy)
      have hMem := congrArg (fun D : Subgroup PSL2 => MulAut.conj a g ∈ D) ha
      refine ⟨fun h => hMem.mp ⟨g,h,rfl⟩,fun h => ?_⟩
      obtain ⟨d,hd,he⟩ := hMem.mpr h
      exact (MulAut.conj a).injective he ▸ hd
    · obtain ⟨b,hb⟩ := hLabels j
      exact ⟨b,b.property,hb⟩
  · let ν := G.wpMeasure 0 (N + 2) (fun _ => 0)
    have hSplit : ν = Measure.sum (fun i => (μ i).map (chart i)) := by
      calc
        ν = ν.restrict (⋃ i, range (chart i)) := (Measure.restrict_eq_self_of_ae_mem hCover).symm
        _ = Measure.sum (fun i => ν.restrict (range (chart i))) :=
          Measure.restrict_iUnion hDisjoint (fun i => (hChart i).measurableSet_range)
        _ = _ := congrArg Measure.sum (funext hLocal)
    change ν.map encode = _
    rw [hSplit,Measure.map_sum hM.aemeasurable,←hCell]
    congr 1
    funext i
    rw [Measure.map_map hM (hChart i).measurable]
    exact congrArg (fun f => (μ i).map f) (funext (hEncode i))

end WP.V5.Brownian.BC
