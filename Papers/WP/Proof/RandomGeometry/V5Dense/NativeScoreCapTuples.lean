import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapChambers
import Papers.WP.Proof.Geometry.ActualOrderedCoarseSingleton
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMixedFactorialCount

/-! Exact arbitrary-order tuples of actual native score caps, using the
original finite orbit catalogue and the physical singleton reconstruction. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups Classical BigOperators
universe u v w z

namespace WP.V5.DenseCapCount

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.Geometry.HyperbolicThin WP.V5.EndpointWaists WP.V5.DenseGeometry WP.RandomGeometry
open WP.Critical WP.V5.Local.PositiveCutCount

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n r : ℕ}
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (X : G.Moduli g n (fun _ => 0))
local notation "B" => A.model g n X
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)
local instance : DiscreteTopology (l).group := chosenSourceLift_discrete (B).surface
local instance : IsCancelSMul (l).group ℍ := chosenSourceLift_free (B).surface

/-- Restrict a true simultaneous ordered window to the same physical waist
with its individual cutoff. -/
private def nativeScoreRestrictWaist {W : ℝ} (σ : Window B r W) (i : Fin r)
    (V : ℝ) (hV : (B).curves.length (σ.val i) ≤ V) : Window B 1 V :=
  let ι := MarkedCut.keepOnlyIndex i
  ⟨σ.val ∘ ι,σ.property.1.comp ι.injective,
    (fun j => σ.property.2.1 (ι j)),
    (fun j k hjk => σ.property.2.2.1 (ι j) (ι k) (ι.injective.ne hjk)),
    (fun _ => hV)⟩

private theorem native_score_restrict_planar_iff {W V : ℝ} (σ : Window B r W) (i : Fin r)
    (hV : (B).curves.length (σ.val i) ≤ V) (S : Finset (Fin n)) :
    (descriptor B (hc g n X) l (β X) σ).PlanarSide i S ↔
      (descriptor B (hc g n X) l (β X) (nativeScoreRestrictWaist A X σ i V hV)).PlanarSide 0 S := by
  exact MarkedCut.native_singleton_planar_side_iff (l).group (nativeTuple B (hc g n X) l σ)
    (nativeTuple_injective B (hc g n X) l σ)
    (nativeTuple_simple B (hc g n X) l σ) (nativeTuple_disjoint B (hc g n X) l σ)
    (source_lift_finite_area (B).surface (hc g n X) l) (β X) i S

variable (t : ℝ) (marks : Set ℝ)
local notation "C" => NativeScoreCapCandidates A hc T β X t marks
local notation "Marks" => ↥(capScoreMarkIndices g n marks)

/-- Every assigned native score cap in an arbitrary simultaneous cut
remains the same original planar side with its original cusp count. -/
theorem native_score_cap_ordered_planar_slots (hg : 1 ≤ g) (W : ℝ) (hW : W < 2*epsilon)
    (u : Fin r ↪ C) (hLen : ∀ i, (B).curves.length ((u i).2.2.val.val 0) ≤ W) :
    let σ := nativeScoreCapWindow A hc T β X t marks hg W hW u u.injective hLen
    ∀ i, ∃ S, (descriptor B (hc g n X) l (β X) σ).PlanarSide i S ∧ S.card = (u i).1.val+2 := by
  intro σ i
  let s := u i
  let V := capScoreRadius P g n (s.1.val+2) t
  let τ := s.2.2.val
  let S₀ := descriptor B (hc g n X) l (β X) τ
  have hCompact : (B).curves.length (σ.val i) ≤ V := τ.property.2.2.2 0
  obtain ⟨hSep,b,hg₀,_,hCard⟩ := native_planar_singleton_shape A hc T X (chosenSourceLift (A.model g n X).surface) (β X) s.2
  have hc₀ : S₀.ConnectedWithin Finset.univ := MarkedCut.cut_connected (l).group
    (nativeTuple B (hc g n X) l τ) (nativeTuple_injective B (hc g n X) l τ)
    (nativeTuple_simple B (hc g n X) l τ) (nativeTuple_disjoint B (hc g n X) l τ)
    (source_lift_finite_area (B).surface (hc g n X) l) (β X)
  have hTwo : S₀.components = 2 := by
    apply le_antisymm (OneEdgeCut.components_le_two S₀ hc₀)
    have hInj : Function.Injective (fun b : Fin 2 => S₀.edgeVertex (0,b)) := by
      intro x y h
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hSep h).elim
      · exact (hSep h.symm).elim
      · rfl
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hInj
  let S := S₀.cuspSet {S₀.edgeVertex (0,b)}
  refine ⟨S, (native_score_restrict_planar_iff A hc β X σ i hCompact S).mpr ?_, hCard⟩
  have hEq : nativeScoreRestrictWaist A X σ i V hCompact = τ := by
    apply Subtype.ext
    funext j
    rw [Fin.eq_zero j]
    rfl
  rw [hEq]
  exact OneEdgeCut.genus_zero_planarSide S₀ hc₀ hTwo _ hg₀

/-- Conversely, each planar slot in a true cut is an entry of the
singleton native score catalogue with the same physical waist. -/
theorem native_score_cap_of_ordered_slot (hg : 1 ≤ g) {W : ℝ}
    (σ : Window B r W) (i : Fin r) (j : Marks)
    (hScore : (B).curves.length (σ.val i) ≤ capScoreRadius P g n (j.val+2) t)
    (S : Finset (Fin n)) (hS : (descriptor B (hc g n X) l (β X) σ).PlanarSide i S)
    (hCard : S.card = j.val+2) :
    ∃ s : C, s.1 = j ∧ s.2.2.val.val 0 = σ.val i := by
  let k : Fin 1 → ℕ := fun _ => j.val+2
  let τ := nativeScoreRestrictWaist A X σ i _ hScore
  have hτ : (descriptor B (hc g n X) l (β X) τ).PlanarSide 0 S :=
    (native_score_restrict_planar_iff A hc β X σ i hScore S).mp hS
  obtain ⟨o,hIso,_⟩ := exists_unique_catalogue A T hc X (β X) τ
  let p : GeneralPlanarOrbit T g n 1 k :=
    ⟨o,fun e => Fin.eq_zero e ▸ ⟨S,(hIso.some.planarSide 0 S).mp hτ,hCard⟩⟩
  obtain ⟨o',ho⟩ := generalPlanar_single_star_surjective H T hg k p
  have hO : o'.val = o := congrArg Subtype.val ho
  have hI : Nonempty ((descriptor B (hc g n X) l (β X) τ).Isomorphism (T.cut o'.val)) := by
    rwa [hO]
  exact ⟨⟨j,o',⟨τ,hI⟩⟩,rfl,rfl⟩

variable (a b : ℝ)

local notation "Caps" => NativeScoreCapCandidates A hc T β X t (Ioc a b)
local notation "J" => CapStarAllocation g n r (fun _ => a) (fun _ => b)
local notation "k" j:max => (fun i => (j i).val+2)
local notation "𝒲" j:max => capStarScoreWindow P g n r (fun i => (j i).val) (fun _ => 0) (fun _ => t)

private abbrev NativeScoreTypedOrbitWindows (W : ℝ) (j : J)
    (o : GeneralPlanarOrbit T g n r (k j)) :=
  {σ : Window B r W //
    Nonempty ((descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut o.val)) ∧
      ∀ i, (B).curves.length (σ.val i) ∈ (𝒲 j) i}

private abbrev NativeScoreAllOrbitWindows (W : ℝ) :=
  Σ j : J, Σ o : GeneralPlanarOrbit T g n r (k j),
    NativeScoreTypedOrbitWindows A hc T β X t a b W j o

private theorem native_score_typed_keys_injective (W : ℝ) :
    Function.Injective (fun d : NativeScoreAllOrbitWindows A hc T β X t a b (r:=r) W =>
      (d.1,d.2.2.val.val)) := by
  rintro ⟨j,o,⟨σ,hσ⟩⟩ ⟨j',o',⟨σ',hσ'⟩⟩ h
  have hj : j = j' := congrArg Prod.fst h
  have hWaist : σ.val = σ'.val := congrArg Prod.snd h
  subst j'
  have hTuple : σ = σ' := Subtype.ext hWaist
  subst σ'
  have hOrbit : o = o' := Subtype.ext (T.cut_classifies o.val o'.val ⟨hσ.1.some.symm.trans hσ'.1.some⟩)
  subst o'
  rfl

/-- Each ordered list of distinct caps in the original compact score band
is counted by exactly one actual ordered cut, with its own cusp-size
allocation and original primitive waist in every slot. -/
private def nativeScoreTupleOrbitEquiv (hg : 1 ≤ g) (W : ℝ) (hW : W < 2*epsilon)
    (hLen : ∀ s : Caps, (B).curves.length (s.2.2.val.val 0) ≤ W) :
    {e : (Fin r ↪ Caps) ≃ NativeScoreAllOrbitWindows A hc T β X t a b (r:=r) W //
      ∀ u, (∀ i, (e u).1 i = (u i).1) ∧
        (e u).2.2.val.val = fun i => (u i).2.2.val.val 0} := by
  let Data := NativeScoreAllOrbitWindows A hc T β X t a b (r:=r) W
  have hMade (u : Fin r ↪ Caps) : ∃ d : Data,
      (∀ i, d.1 i = (u i).1) ∧ d.2.2.val.val = fun i => (u i).2.2.val.val 0 := by
    let σ := nativeScoreCapWindow A hc T β X t (Ioc a b) hg W hW u u.injective (fun i => hLen (u i))
    let j : J := fun i => (u i).1
    obtain ⟨o,hIso,_⟩ := exists_unique_catalogue A T hc X (β X) σ
    have hSides := native_score_cap_ordered_planar_slots A hc T β X t (Ioc a b)
      hg W hW u (fun i => hLen (u i))
    let p : GeneralPlanarOrbit T g n r (k j) := ⟨o,fun i => by
      obtain ⟨S,hS,hCard⟩ := hSides i
      exact ⟨S,(hIso.some.planarSide i S).mp hS,hCard⟩⟩
    have hB i : (B).curves.length (σ.val i) ∈ (𝒲 j) i := by
      let E := primitiveEquiv (B).surface (hc g n X) (B).curves l
      have hPos : 0 < (B).curves.length (σ.val i) := by
        rw [←primitiveEquiv_length (B).surface (hc g n X) (B).curves l]
        exact Classes.length_pos (l).group (E (σ.val i))
      exact ⟨by simpa [capScoreRadius] using hPos,(u i).2.2.val.property.2.2.2 0⟩
    exact ⟨⟨j,p,⟨σ,hIso,hB⟩⟩,fun _ => rfl,rfl⟩
  choose build hBuild using hMade
  refine ⟨Equiv.ofBijective build ⟨?_,?_⟩,?_⟩
  · intro u v he
    have hValue := congrArg (fun d : Data => d.2.2.val.val) he
    apply Function.Embedding.ext
    intro i
    apply native_score_cap_waist_injective A hc T β hg X t (Ioc a b)
    exact congrFun ((hBuild u).2.symm.trans (hValue.trans (hBuild v).2)) i
  · rintro ⟨j,o,⟨σ,hIso,hI⟩⟩
    have hSlot (i : Fin r) : ∃ s : Caps, s.1 = j i ∧ s.2.2.val.val 0 = σ.val i := by
      obtain ⟨S,hS,hcusp⟩ := o.property i
      exact native_score_cap_of_ordered_slot A hc T β X t (Ioc a b) hg σ i (j i) (hI i).2 S
        ((hIso.some.planarSide i S).mpr hS) hcusp
    choose u hu using hSlot
    have hInj : Function.Injective u := by
      intro i j' h
      apply σ.property.1
      exact ((hu i).2.symm.trans (congrArg (fun s : Caps => s.2.2.val.val 0) h)).trans (hu j').2
    let v : Fin r ↪ Caps := ⟨u,hInj⟩
    refine ⟨v, native_score_typed_keys_injective A hc T β X t a b W ?_⟩
    apply Prod.ext
    · exact funext fun i => ((hBuild v).1 i).trans (hu i).1
    · exact (hBuild v).2.trans (funext fun i => (hu i).2)

  · exact hBuild


/-- Distinct original caps in the shared compact band with an individual
length filter at each slot and each original cusp type. -/
abbrev NativeFilteredScoreTuples (test : Fin r → ℕ → Set ℝ) :=
  {u : Fin r ↪ Caps // ∀ i, (B).curves.length ((u i).2.2.val.val 0) ∈ test i ((u i).1.val+2)}

/-- The exact physical cut expansion allows different score intervals
and different mark ranges at the different slots. The one marked
coordinate and the original physical waist are preserved at each slot
of the master cut equivalence. -/
theorem native_filtered_score_tuple_eq_cut_sum (hg : 1 ≤ g)
    (W : ℝ) (hW : W < 2*epsilon) (hLen : ∀ s : Caps, (B).curves.length (s.2.2.val.val 0) ≤ W)
    (test : Fin r → ℕ → Set ℝ) :
    (Fintype.card (NativeFilteredScoreTuples A hc T β X t a b test) : ℝ≥0∞) =
      ∑ j : J, ∑ o : GeneralPlanarOrbit T g n r (k j),
        trueShapeLengthSum A hc β (T.cut o.val) W
          (pantsWindowTest (fun i => (𝒲 j) i ∩ test i ((j i).val+2))) X := by
  let Data := NativeScoreAllOrbitWindows A hc T β X t a b (r:=r) W
  let E := nativeScoreTupleOrbitEquiv A hc T β X t a b (r:=r) hg W hW hLen
  let filter (d : Data) := ∀ i, (B).curves.length (d.2.2.val.val i) ∈ test i ((d.1 i).val+2)
  let ex : NativeFilteredScoreTuples A hc T β X t a b test ≃ Subtype filter :=
    E.val.subtypeEquiv (fun u => by
      obtain ⟨hTag,hCurve⟩ := E.property u
      change (∀ i, (B).curves.length ((u i).2.2.val.val 0) ∈ test i ((u i).1.val+2)) ↔
        (∀ i, (B).curves.length ((E.val u).2.2.val.val i) ∈ test i (((E.val u).1 i).val+2))
      simp only [hTag,hCurve])
  let 𝒱 (j : J) (i : Fin r) := (𝒲 j) i ∩ test i ((j i).val+2)
  let Target (j : J) (o : GeneralPlanarOrbit T g n r (k j)) :=
    {σ : Window B r W //
      Nonempty ((descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut o.val)) ∧
        ∀ i, (B).curves.length (σ.val i) ∈ 𝒱 j i}
  let pack : Subtype filter ≃ Σ j : J, Σ o : GeneralPlanarOrbit T g n r (k j), Target j o :=
    { toFun := fun ⟨⟨j,o,σ,hI,hV⟩,h⟩ => ⟨j,o,σ,hI,fun i => ⟨hV i,h i⟩⟩
      invFun := fun ⟨j,o,σ,hI,hV⟩ => ⟨⟨j,o,σ,hI,fun i => (hV i).1⟩,fun i => (hV i).2⟩
      left_inv := by rintro ⟨⟨_,_,_,_,_⟩,_⟩; rfl
      right_inv := by rintro ⟨_,_,_,_,_⟩; rfl }
  rw [Fintype.card_congr (ex.trans pack),Fintype.card_sigma,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.card_sigma,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro o _
  unfold trueShapeLengthSum
  rw [tsum_fintype,Fintype.card_subtype,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Nat.cast_one]
  change (if
    Nonempty ((descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut o.val)) ∧
      (∀ i, (B).curves.length (σ.val i) ∈ 𝒱 j i) then (1:ℝ≥0∞) else 0) =
    if Nonempty ((descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut o.val)) then
      pantsWindowTest (𝒱 j) (fun i => (B).curves.length (σ.val i)) else 0
  simp only [pantsWindowTest]
  split_ifs <;> simp_all

/-- The actual falling factorial has the exact ordered native cut expansion
in the fixed score prefix. All star and nonstar physical configurations
are counted with the same original multiplicities. -/
theorem native_score_cap_falling_factorial_eq_cut_sum (hg : 1 ≤ g)
    (W : ℝ) (hW : W < 2*epsilon) (hLen : ∀ s : Caps, (B).curves.length (s.2.2.val.val 0) ≤ W) :
    ((Fintype.card Caps).descFactorial r : ℝ≥0∞) =
      ∑ j : J, ∑ o : GeneralPlanarOrbit T g n r (k j),
        trueShapeLengthSum A hc β (T.cut o.val) W (pantsWindowTest (𝒲 j)) X := by
  have h := Fintype.card_congr (nativeScoreTupleOrbitEquiv A hc T β X t a b (r:=r) hg W hW hLen).val
  rw [Fintype.card_embedding_eq,Fintype.card_fin] at h
  rw [h]
  change (Fintype.card (Σ j : J, Σ o : GeneralPlanarOrbit T g n r (k j),
    NativeScoreTypedOrbitWindows A hc T β X t a b W j o) : ℝ≥0∞) = _
  rw [Fintype.card_sigma,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.card_sigma,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro o _
  unfold trueShapeLengthSum
  rw [tsum_fintype,Fintype.card_subtype,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [pantsWindowTest]
  split_ifs <;> simp_all

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T) (Col : CollarGeometry G H T)

include Slices MI Col in
/-- Every fixed-order factorial moment of the native count agrees with the
original moment already analyzed by P.1. The equality is under the actual
WP law and permits the full nonstar contribution at finite genus. -/
theorem native_score_cap_falling_factorial_moment_eq (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgree A hc β W₀ (show WP.Stable g n by unfold WP.Stable; omega))
    (W : ℝ) (hW : W < 2*epsilon) (hW' : W < 2*Real.arsinh 1)
    (hLen : ∀ Y (s : NativeScoreCapCandidates A hc T β Y t (Ioc a b)),
      (A.model g n Y).curves.length (s.2.2.val.val 0) ≤ W)
    (hSub : ∀ (j : J) i, (𝒲 j) i ⊆ Icc 0 W) :
    let m (Y : G.Moduli g n (fun _ => 0)) :=
      (Fintype.card (NativeScoreCapCandidates A hc T β Y t (Ioc a b))).descFactorial r
    let μ := wpProbability G g n
    Measurable m ∧ (∫⁻ Y, (m Y:ℝ≥0∞) ∂μ) =
      ENNReal.ofReal (∫ Y : G.Moduli g n (fun _ => 0),
        (Nat.card (CapRectangleTuple H Y W (fun _ : Fin r => 0) (fun _ => t)
          (fun _ => a) (fun _ => b)) : ℝ) ∂μ) := by
  intro m μ
  let I (j : J) := 𝒲 j
  let F (j : J) := pantsWindowTest (I j)
  let Q (j : J) (o : GeneralPlanarOrbit T g n r (k j)) := trueShapeLengthSum A hc β (T.cut o.val) W (F j)
  let R (j : J) (o : GeneralPlanarOrbit T g n r (k j)) := T.orbitSum o.val (F j)
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  have h11 : (g,n) ≠ (1,1) := fun h => by have h' := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have h' := congrArg Prod.snd h; omega
  have hF (j : J) : Measurable (F j) := pantsWindowTest_measurable (I j) fun _ => measurableSet_Ioc
  have hR (j : J) (o : GeneralPlanarOrbit T g n r (k j)) : Measurable (R j o) :=
    MI.orbitSum_measurable o.val _ (hF j)
  have hQ (j : J) (o : GeneralPlanarOrbit T g n r (k j)) :
      Measurable (Q j o) ∧ (∫⁻ Y, Q j o Y ∂μ) = ∫⁻ Y, R j o Y ∂μ := by
    have h := WP.V5.Stage1.TrueCutClassical.genuine_marked_length_cut A hc W₀ Slices β hs
      hLabels h11 h20 r (T.cut o.val) (T.cut_stable o.val) (T.cut_connected o.val)
      (T.cut_euler o.val) W (F j) (hF j)
    have htest : (fun x : Fin r → ℝ => cutLengthTest r W x * F j x) = F j := by
      funext x
      rw [cutLengthTest_eq_pantsWindowTest]
      by_cases hx : ∀ i, x i ∈ I j i
      · have hbox (i : Fin r) : x i ∈ Icc 0 W := hSub j i (hx i)
        simp [F,pantsWindowTest,hx,hbox]
      · simp [F,pantsWindowTest,hx]
    refine ⟨h.1,?_⟩
    change (∫⁻ Y, Q j o Y ∂wpProbability G g n) = ∫⁻ Y, R j o Y ∂wpProbability G g n
    simp only [wpProbability,lintegral_smul_measure,smul_eq_mul]
    congr 1
    change (∫⁻ Y, trueShapeLengthSum A hc β (T.cut o.val) W (F j) Y ∂G.wpMeasure g n (fun _ => 0)) = _
    change _ = ∫⁻ Y, T.orbitSum o.val (F j) Y ∂G.wpMeasure g n (fun _ => 0)
    let test := fun x : Fin r → ℝ => cutLengthTest r W x * F j x
    have hTest : test = F j := htest
    have hMeas : Measurable test := (cutLengthTest_measurable r W).mul (hF j)
    rw [h.2]
    conv_rhs => rw [←hTest]
    rw [MI.orbit_integral o.val hs h11 h20 test hMeas]
    congr 1
    simpa only [test,mul_assoc] using positive_box_kernel_eq r W
      (fun x => F j x * ENNReal.ofReal ((T.cut o.val).volumeProduct G x))
  let old (Y : G.Moduli g n (fun _ => 0)) :=
    Nat.card (CapRectangleTuple H Y W (fun _ : Fin r => 0) (fun _ => t) (fun _ => a) (fun _ => b))
  have hm : (fun Y => (m Y:ℝ≥0∞)) = fun Y => ∑ j : J, ∑ o, Q j o Y := by
    funext Y
    exact native_score_cap_falling_factorial_eq_cut_sum A hc T β Y t a b (r:=r)
      (by omega) W hW (hLen Y)
  have ho : (fun Y => (old Y:ℝ≥0∞)) = fun Y => ∑ j : J, ∑ o, R j o Y := by
    funext Y
    dsimp only [old]
    rw [capRectangleTuple_card H (by omega) hn,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [←generalPlanarTupleWindowSum_test_eq_count H Y (k j) W (I j)]
    have h := generalPlanar_weighted_orbit_sum T Col (by omega) Y (k j) W hW' (F j)
      (pantsWindowTest_support (I j) W (hSub j))
    simpa only [tsum_fintype] using h.symm
  have hMeasM : Measurable (fun Y => (m Y:ℝ≥0∞)) := by
    rw [hm]
    exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun o _ => (hQ j o).1
  have hInt : (∫⁻ Y, (m Y:ℝ≥0∞) ∂μ) = ∫⁻ Y, (old Y:ℝ≥0∞) ∂μ := by
    rw [hm,ho,lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ fun o _ => (hQ j o).1),
      lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ fun o _ => hR j o)]
    apply Finset.sum_congr rfl
    intro j _
    rw [lintegral_finsetSum _ (fun o _ => (hQ j o).1),lintegral_finsetSum _ (fun o _ => hR j o)]
    exact Finset.sum_congr rfl (fun o _ => (hQ j o).2)
  refine ⟨(MeasurableEmbedding.natCast (α:=ℝ≥0∞)).measurable_comp_iff.mp hMeasM, ?_⟩
  change (∫⁻ Y, (m Y:ℝ≥0∞) ∂μ) = ENNReal.ofReal (∫ Y, (old Y:ℝ) ∂μ)
  let : IsFiniteMeasure μ := wpProbability_isFinite G g n
  have hOld : Integrable (fun Y => (old Y:ℝ)) μ := by
    simp_rw [old,capRectangleTuple_card H (by omega : 1 ≤ g) hn,Nat.cast_sum]
    exact integrable_finsetSum _ (fun j _ => generalPlanarWindowCount_integrable H T Col MI
      (by omega) (k j) W hW' (I j) (fun _ => measurableSet_Ioc) (hSub j) μ)
  rw [ofReal_integral_eq_lintegral_ofReal hOld (ae_of_all _ fun Y => Nat.cast_nonneg (old Y))]
  simp_rw [ENNReal.ofReal_natCast]
  exact hInt

end WP.V5.DenseCapCount
