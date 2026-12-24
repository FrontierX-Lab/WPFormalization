import Papers.WP.Proof.RandomGeometry.PrimitiveNonseparatingCuts
import Papers.WP.Proof.RandomGeometry.PrimitiveSeparatingVolumes
import Papers.WP.Proof.Spectral.Huang.NativeQuadraticWaist.NativePantsVolume
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Source

/-! The original one-edge orbits in the two stable signatures excluded by
the generic Mirzakhani integration interface. These calculations concern the
actual cut orientation factor and the genera and physical boundary counts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set MeasureTheory
open scoped BigOperators

namespace WP.V5.AnnularMean
open WP.External WP.RandomGeometry WP.Critical
open WP.External.HyperbolicPacking WP.V5.Local.TupleIntegral WP.V5.Stage1.AnnularBound
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.PositiveTupleSplit

private theorem orientationIndex_two_of_all_flip {n : ℕ} (D : MulticurveCutData n 1)
    (hFlip : D.FlipPreserves (fun _ => true)) : D.orientationStabilizerIndex = 2 := by
  have hPreserves (b : Fin 1 → Bool) : D.FlipPreserves b := by
    have h : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
    rw [h]
    cases b 0
    · exact ⟨Equiv.refl _, by simp, by simp, by simp⟩
    · exact hFlip
  let E : {b : Fin 1 → Bool // D.FlipPreserves b} ≃ (Fin 1 → Bool) :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun b => ⟨⟨b,hPreserves b⟩,rfl⟩⟩
  rw [MulticurveCutData.orientationStabilizerIndex, Nat.card_congr E]
  simp [Nat.card_eq_fintype_card]

private theorem loop_orientationIndex {n : ℕ} (D : MulticurveCutData n 1)
    (hD : D.components = 1) : D.orientationStabilizerIndex = 2 := by
  apply orientationIndex_two_of_all_flip
  exact ⟨Equiv.refl _, by simp, by simp, fun e j => OneEdgeCut.vertex_eq D hD _ _⟩

private theorem split_orientationIndex (D : MulticurveCutData 0 1)
    (hGenus : ∀ c, D.genus c = 1) : D.orientationStabilizerIndex = 2 := by
  classical
  apply orientationIndex_two_of_all_flip
  let a := D.edgeVertex (0,0)
  let b := D.edgeVertex (0,1)
  refine ⟨Equiv.swap a b, fun c => (hGenus _).trans (hGenus c).symm, fun i => Fin.elim0 i, ?_⟩
  intro e j
  have he : e = 0 := Subsingleton.elim _ _
  subst e
  fin_cases j
  · exact Equiv.swap_apply_left a b
  · exact Equiv.swap_apply_right a b

private theorem genus_positive_of_small_cusp_split {n : ℕ} (D : MulticurveCutData n 1)
    (hn : n ≤ 1) (hc : D.ConnectedWithin Finset.univ) (hD : D.components = 2)
    (hs : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c)) : ∀ c, 1 ≤ D.genus c := by
  let σ := (OneEdgeCut.separatingRealization D hc hD).cusps
  have hC := cutCuspHistogram_sum σ
  rw [Fin.sum_univ_two] at hC
  have hb := OneEdgeCut.separating_boundaryCounts D hc hD
  change D.boundaryCount (D.edgeVertex (0,0)) = cutCuspHistogram σ 0 + 1 ∧
    D.boundaryCount (D.edgeVertex (0,1)) = n - cutCuspHistogram σ 0 + 1 at hb
  intro c
  have h := hs c
  unfold WP.Stable at h
  rcases OneEdgeCut.vertex_endpoints D hc c with hc₀ | hc₁
  · rw [hc₀, hb.1] at h
    rw [hc₀]
    omega
  · rw [hc₁, hb.2] at h
    rw [hc₁]
    omega

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- Cutting an actual one-waist orbit of the once-punctured torus gives one
pair of pants, with a free side flip of the cut. -/
theorem once_punctured_torus_waist_cut (o : T.Orbit 1 1 1) :
    let D := T.cut o
    D.orientationStabilizerIndex = 2 ∧ D.components = 1 ∧
      ∀ c, D.genus c = 0 ∧ D.boundaryCount c = 3 := by
  let D := T.cut o
  have hc := T.cut_connected o
  have hD : D.components = 1 := by
    rcases OneEdgeCut.components_one_or_two D hc with h₁ | h₂
    · exact h₁
    · have hp := genus_positive_of_small_cusp_split D le_rfl hc h₂ (T.cut_stable o)
      have he := OneEdgeCut.endpoint_genus_sum D hc h₂ (T.cut_euler o)
      have ha := hp (D.edgeVertex (0,0))
      have hb := hp (D.edgeVertex (0,1))
      omega
  exact ⟨loop_orientationIndex D hD,hD, fun c =>
    ⟨OneEdgeCut.one_component_genus D hD (T.cut_euler o) c,
      OneEdgeCut.one_component_boundaryCount D hD c⟩⟩

/-- A closed genus-two one-waist orbit cuts into one two-holed torus or two
one-holed tori. Both cut descriptors have two side assignments. -/
theorem closed_genus_two_waist_cut (o : T.Orbit 2 0 1) :
    let D := T.cut o
    D.orientationStabilizerIndex = 2 ∧
      ((D.components = 1 ∧ ∀ c, D.genus c = 1 ∧ D.boundaryCount c = 2) ∨
        (D.components = 2 ∧ ∀ c, D.genus c = 1 ∧ D.boundaryCount c = 1)) := by
  let D := T.cut o
  have hc := T.cut_connected o
  rcases OneEdgeCut.components_one_or_two D hc with h₁ | h₂
  · exact ⟨loop_orientationIndex D h₁, Or.inl ⟨h₁, fun c =>
        ⟨OneEdgeCut.one_component_genus D h₁ (T.cut_euler o) c,
          OneEdgeCut.one_component_boundaryCount D h₁ c⟩⟩⟩
  · have hp := genus_positive_of_small_cusp_split D (Nat.zero_le 1) hc h₂ (T.cut_stable o)
    have ha := hp (D.edgeVertex (0,0))
    have hb := hp (D.edgeVertex (0,1))
    have he := OneEdgeCut.endpoint_genus_sum D hc h₂ (T.cut_euler o)
    have hgen (c : Fin D.components) : D.genus c = 1 := by
      rcases OneEdgeCut.vertex_endpoints D hc c with rfl | rfl <;> omega
    let σ := (OneEdgeCut.separatingRealization D hc h₂).cusps
    have hC := cutCuspHistogram_sum σ
    rw [Fin.sum_univ_two] at hC
    have hbc := OneEdgeCut.separating_boundaryCounts D hc h₂
    change D.boundaryCount (D.edgeVertex (0,0)) = cutCuspHistogram σ 0 + 1 ∧
      D.boundaryCount (D.edgeVertex (0,1)) = 0 - cutCuspHistogram σ 0 + 1 at hbc
    refine ⟨split_orientationIndex D hgen, Or.inr ⟨h₂,fun c => ⟨hgen c,?_⟩⟩⟩
    change D.boundaryCount c = 1
    rcases OneEdgeCut.vertex_endpoints D hc c with hc₀ | hc₁
    · rw [hc₀,hbc.1]
      omega
    · rw [hc₁,hbc.2]
      simp

private theorem exists_loop_waist_orbit {g n : ℕ} (hg : 1 ≤ g)
    (hs : WP.Stable (g-1) (n+2)) : ∃ o : T.Orbit g n 1, (T.cut o).components = 1 := by
  let D : MulticurveCutData n 1 := ⟨1,fun _ => g-1,fun _ => 0,fun _ => 0⟩
  have hD : D.components = 1 := rfl
  have hStable (c : Fin D.components) : WP.Stable (D.genus c) (D.boundaryCount c) := by
    rw [OneEdgeCut.one_component_boundaryCount D hD c]
    exact hs
  have hConnected : D.ConnectedWithin Finset.univ := by
    refine ⟨⟨0,Finset.mem_univ _⟩, fun a _ b _ => ?_⟩
    rw [OneEdgeCut.vertex_eq D hD b a]
  have hEuler : (∑ c,D.genus c) + 1 + 1 = g + D.components := by
    rw [OneEdgeCut.sum_one_component D hD 0]
    change g-1+1+1 = g+1
    omega
  obtain ⟨o,⟨e⟩⟩ := T.cut_realizes D hStable hConnected hEuler
  exact ⟨o,by simpa [hD] using (Fintype.card_congr e.vertexEquiv).symm⟩

private theorem exists_split_genus_two_waist_orbit :
    ∃ o : T.Orbit 2 0 1, (T.cut o).components = 2 := by
  let D : MulticurveCutData 0 1 := ⟨2,fun _ => 1,fun i => Fin.elim0 i,Prod.snd⟩
  have hD : D.components = 2 := rfl
  have hConnected : D.ConnectedWithin Finset.univ := by
    refine ⟨⟨D.edgeVertex (0,0), Finset.mem_univ _⟩, ?_⟩
    intro a ha b hb
    have h (c : Fin D.components) : c = D.edgeVertex (0,0) ∨ c = D.edgeVertex (0,1) := by
      change (c : Fin 2) = 0 ∨ (c : Fin 2) = 1
      fin_cases c <;> simp
    have ha' := h a
    have hb' := h b
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨ha,hb,0,Or.inl ⟨rfl,rfl⟩⟩
    · exact Relation.ReflTransGen.single ⟨ha,hb,0,Or.inr ⟨rfl,rfl⟩⟩
    · exact Relation.ReflTransGen.refl
  have hStable (c : Fin D.components) : WP.Stable (D.genus c) (D.boundaryCount c) := by
    have hpos := CutGraphData.boundaryCount_pos D (by norm_num) hConnected c
    change WP.Stable 1 (D.boundaryCount c)
    unfold WP.Stable
    omega
  have hEuler : (∑ c,D.genus c) + 1 + 1 = 2 + D.components := by
    change (∑ _ : Fin 2, (1 : ℕ)) + 1 + 1 = 2+2
    simp
  obtain ⟨o,⟨e⟩⟩ := T.cut_realizes D hStable hConnected hEuler
  exact ⟨o,by simpa [hD] using (Fintype.card_congr e.vertexEquiv).symm⟩

private theorem one_component_waist_orbit_unique {g n : ℕ} {o p : T.Orbit g n 1}
    (ho : (T.cut o).components = 1) (hp : (T.cut p).components = 1) : o = p :=
  T.cut_classifies o p (OneEdgeCut.one_component_isomorphism (T.cut o)
    ho hp (T.cut_euler o) (T.cut_euler p))

private theorem split_genus_two_waist_orbit_unique {o p : T.Orbit 2 0 1}
    (ho : (T.cut o).components = 2) (hp : (T.cut p).components = 2) : o = p := by
  have hGenus (i : T.Orbit 2 0 1) (hi : (T.cut i).components = 2)
      (c : Fin (T.cut i).components) : (T.cut i).genus c = 1 := by
    rcases (closed_genus_two_waist_cut T i).2 with h | h
    · omega
    · exact (h.2 c).1
  let e := OneEdgeCut.endpointEquiv (T.cut o) (T.cut_connected o) ho
  let f := OneEdgeCut.endpointEquiv (T.cut p) (T.cut_connected p) hp
  apply T.cut_classifies o p
  refine ⟨⟨e.symm.trans f,fun _ => false,
    fun c => (hGenus p hp _).trans (hGenus o ho c).symm,fun i => Fin.elim0 i,?_⟩⟩
  intro i j
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change f (e.symm (e j)) = f j
  rw [e.symm_apply_apply]

/-- Precisely one unoriented simple one-waist orbit on the once-punctured torus. -/
theorem once_punctured_torus_waist_orbit_card : Fintype.card (T.Orbit 1 1 1) = 1 := by
  obtain ⟨o,ho⟩ := exists_loop_waist_orbit T (g := 1) (n := 1) (by decide) (by decide)
  let _ : Unique (T.Orbit 1 1 1) :=
    ⟨⟨o⟩,fun p => one_component_waist_orbit_unique T (once_punctured_torus_waist_cut T p).2.1 ho⟩
  exact Fintype.card_unique

/-- Precisely two unoriented simple one-waist orbits on the closed genus-two
surface, one nonseparating and one separating. -/
theorem closed_genus_two_waist_orbit_card : Fintype.card (T.Orbit 2 0 1) = 2 := by
  obtain ⟨o,ho⟩ := exists_loop_waist_orbit T (g := 2) (n := 0) (by decide) (by decide)
  obtain ⟨p,hp⟩ := exists_split_genus_two_waist_orbit T
  have hne : o ≠ p := by
    rintro rfl
    omega
  let F (b : Bool) := if b then p else o
  have hF : Function.Bijective F := by
    constructor
    · intro a b h
      cases a <;> cases b <;> simp_all [F, Ne.symm hne]
    · intro i
      rcases (closed_genus_two_waist_cut T i).2 with hi | hi
      · exact ⟨false,one_component_waist_orbit_unique T ho hi.1⟩
      · exact ⟨true,split_genus_two_waist_orbit_unique T hp hi.1⟩
  rw [← Fintype.card_congr (Equiv.ofBijective F hF), Fintype.card_bool]

/-- The once-punctured torus has the exact pair-of-pants WP cut volume at
its two physical cuff lengths and its original cusp. -/
theorem once_punctured_torus_waist_volume (o : T.Orbit 1 1 1) (L : ℝ) (hL : 0 ≤ L) :
    (T.cut o).volumeProduct G (fun _ => L) = 1 := by
  let D := T.cut o
  obtain ⟨_,hD,hShape⟩ := once_punctured_torus_waist_cut T o
  let c : Fin D.components := D.edgeVertex (0,0)
  change (∏ d : Fin D.components, wpVolume G (D.genus d) (D.boundaryCount d)
    (D.boundaryLengths (fun _ => L) d)) = 1
  rw [OneEdgeCut.prod_one_component D hD c]
  have h (N : ℕ) (hN : N = 3) (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i) :
      wpVolume G 0 N x = 1 := by
    subst N
    exact WP.V5.Spectral.NativeQuadraticWaistProof.actual_pants_volume G x hx
  rw [(hShape c).1]
  exact h _ (hShape c).2 _ (multicurve_boundaryLengths_nonneg D _ (fun _ => hL) c)

private theorem closed_boundaryLengths (D : MulticurveCutData 0 1)
    (c : Fin D.components) (L : ℝ) :
    D.boundaryLengths (fun _ => L) c = fun _ => L := by
  funext i
  unfold MulticurveCutData.boundaryLengths
  split
  · rename_i z _
    exact Fin.elim0 z.val
  · rfl

/-- Exact full-orbifold cut kernels on the two physical genus-two orbits. -/
theorem closed_genus_two_waist_volume (o : T.Orbit 2 0 1) (L : ℝ) :
    (T.cut o).volumeProduct G (fun _ => L) =
      if (T.cut o).components = 1 then wpVolume G 1 2 (fun _ => L)
      else (wpVolume G 1 1 (fun _ => L)) ^ 2 := by
  let D := T.cut o
  have hProduct (b : ℕ) (hs : ∀ c, D.genus c = 1 ∧ D.boundaryCount c = b) :
      D.volumeProduct G (fun _ => L) = (wpVolume G 1 b (fun _ => L)) ^ D.components := by
    unfold MulticurveCutData.volumeProduct
    simp only [closed_boundaryLengths]
    calc
      _ = ∏ _ : Fin D.components, wpVolume G 1 b (fun _ => L) := by
        apply Finset.prod_congr rfl
        intro c _
        rw [(hs c).1,(hs c).2]
      _ = _ := by simp
  rcases (closed_genus_two_waist_cut T o).2 with ⟨hq,hs⟩ | ⟨hq,hs⟩
  · have hp := hProduct 2 hs
    simpa only [D,hq,ite_true,pow_one] using hp
  · have hp := hProduct 1 hs
    simpa only [D,hq,show (2 : ℕ) ≠ 1 by decide,ite_false] using hp

/-- The signed (W.8) holds at every signature for nonpositive cutoffs and
for factorial order greater than two. -/
theorem actual_waist_w8_degenerate_window (A : AmbientRealization H) {g n : ℕ}
    (R : ℝ) (j : ℕ) (hj : 0 < j) (hDegenerate : R ≤ 0 ∨ 2 < j) (f : WindowTuple R j → ℝ) :
    let q := annularWeight R j f
    let waist (X : G.Moduli g n (fun _ => 0)) :=
      ∑' γ : SimpleCurve (A.model g n X),
        hyperbolicSignedFibre ((A.model g n X).curves.length γ.val)
          ((A.model g n X).curves.representative γ.val).period_pos R j (extendWindowTest f)
    Integrable waist (wpProbability G g n) ∧
    (∫ X, waist X ∂wpProbability G g n) =
      ∑ o : T.Orbit g n 1, ((T.cut o).orientationStabilizerIndex : ℝ)⁻¹ *
        ∫ L in Icc 0 R, q L * L * ((T.cut o).volumeProduct G (fun _ => L) / cuspVolume G g n) := by
  dsimp only
  simp_rw [source_annular_sum_eq _ R j hj f]
  let q := annularWeight R j f
  have hz (L : ℝ) (hLR : L ≤ R) : q L = 0 := by
    by_cases hL : 0 < L
    · have hOrder := hDegenerate.resolve_left (not_le.mpr (hL.trans_le hLR))
      change annularWeight R j f L = 0
      rw [annularWeight_pos R j f L hL]
      exact (window_fibres_vanish_above_two L hL R j hOrder f).2
    · exact annularWeight_nonpos R j f L (le_of_not_gt hL)
  have hSum (X : G.Moduli g n (fun _ => 0)) : actualSimpleSum (A.model g n X) R q = 0 := by
    apply Finset.sum_eq_zero
    intro γ hγ
    exact hz _ ((mem_actualSimpleFamily _ _ _).mp hγ).1
  have hIntegral (o : T.Orbit g n 1) :
      (∫ L in Icc 0 R, q L * L * ((T.cut o).volumeProduct G (fun _ => L) / cuspVolume G g n)) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro L hL
    simp [hz L hL.2]
  change Integrable (fun X => actualSimpleSum (A.model g n X) R q) (wpProbability G g n) ∧
    (∫ X, actualSimpleSum (A.model g n X) R q ∂wpProbability G g n) =
      ∑ o : T.Orbit g n 1, ((T.cut o).orientationStabilizerIndex : ℝ)⁻¹ *
        ∫ L in Icc 0 R, q L * L * ((T.cut o).volumeProduct G (fun _ => L) / cuspVolume G g n)
  simp [hSum,hIntegral]

end WP.V5.AnnularMean
