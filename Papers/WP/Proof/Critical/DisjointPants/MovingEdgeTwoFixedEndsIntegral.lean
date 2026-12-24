import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeConditionalEstimate
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeCuspRemovalRate
import Papers.WP.Proof.RandomGeometry.PantsOrbitLabels

/-! The ordered one-edge complement with two fixed old ends. The two
specified labels are fixed before the sum, and the pants factor is one
at the actual, possibly positive, old boundary lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w z

namespace WP.V5.Critical.DisjointPants

open Set Finset MeasureTheory WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.DenseGeometry.LengthSimplex WP.V5.Stage1.MovingEdgeBoundaryCost
open scoped BigOperators ENNReal Classical _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g N r : ℕ}

private theorem one_edge_leaf_and_root_boundary_count (D : MulticurveCutData N 1)
    (v : Fin D.components) (hLeaf : PantsLeafData D 0 v)
    (hCon : D.ConnectedWithin Finset.univ) :
    let root := pantsLeafRoot D (fun _ => v) 0
    D.boundaryCount root = N-1 := by
  let leaf : Fin 1 → Fin D.components := fun _ => v
  have hL (i : Fin 1) : PantsLeafData D i (leaf i) := (Subsingleton.elim (0 : Fin 1) i) ▸ hLeaf
  let V := pantsStarVertexEquiv D leaf hL hCon 0
  have hAll : (∑ c, D.boundaryCount c) = N+2 := by
    have he := Fintype.card_congr D.totalBoundaryEquiv
    simpa only [MulticurveCutData.boundaryCount,Fintype.card_sigma,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,one_mul] using he
  have hSum : D.boundaryCount (pantsLeafRoot D leaf 0) + D.boundaryCount v = N+2 := by
    rw [← hAll,← Equiv.sum_comp V D.boundaryCount,Fin.sum_univ_two]
    have hV₁ : V (1 : Fin 2) = v := pantsStarVertexEquiv_succ D leaf hL hCon 0 0
    rw [hV₁]
    rfl
  have hThree := pantsLeaf_boundaryCount D 0 v hLeaf
  change D.boundaryCount (pantsLeafRoot D leaf 0) = N-1
  omega

private theorem marked_lengths_nonnegative {D : MulticurveCutData N 1}
    (s : Fin N → ℝ) (hs : ∀ i,0 ≤ s i) (x : Fin 1 → ℝ) (hx : ∀ i,0 ≤ x i)
    (v : Fin D.components) (j : Fin (D.boundaryCount v)) :
    0 ≤ markedLengths D s x v j := by
  unfold markedLengths
  split
  · exact hs _
  · exact hx _

private theorem planar_leaf_marked_volume_one (D : MulticurveCutData N 1)
    (v : Fin D.components) (hv : PantsLeafData D 0 v)
    (s : Fin N → ℝ) (hs : ∀ i,0 ≤ s i) (x : Fin 1 → ℝ) (hx : ∀ i,0 ≤ x i) :
    wpVolume G (D.genus v) (D.boundaryCount v) (markedLengths D s x v) = 1 := by
  have hSt : Stable (D.genus v) (D.boundaryCount v) := by
    rw [hv.genus_zero,pantsLeaf_boundaryCount D 0 v hv]; norm_num [Stable]
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hSt
    (marked_lengths_nonnegative s hs x hx v),hv.genus_zero]
  have hPant (m : ℕ) (hm : m=3) (y : Fin m → ℝ) : boundaryVolumeModel P 0 m y = 1 := by
    subst m
    exact pants_boundary_volume_genus_zero_three P y
  exact hPant _ (pantsLeaf_boundaryCount D 0 v hv) _

/-- The exact fixed-length kernel of the two-old-end one-edge shape has
the unit pants factor and the unchanged positive-boundary denominator.
The remaining factor has genus `g` and `N-1` ends. -/
theorem conditional_fixed_pair_one_edge_integral
    (o : T.Orbit g N 1) (v : Fin (T.cut o).components)
    (hv : PantsLeafData (T.cut o) 0 v) (hr : r ≤ N) (s : Fin r → ℝ)
    (hs : ∀ i,0 ≤ s i) (B : ℝ) :
    let D := T.cut o
    let root := pantsLeafRoot D (fun _ => v) 0
    D.genus root = g ∧ D.boundaryCount root = N-1 ∧
    conditionalComplementOrbitIntegral T o hr s B =
      T.coefficient o * ENNReal.ofReal
        (∫ x : Fin 1 → ℝ in simplex 1 B,
          (wpVolume G (D.genus root) (D.boundaryCount root)
            (markedLengths D (activeBoundaryLengths hr s) x root) /
            wpVolume G g N (activeBoundaryLengths hr s))*x 0) := by
  let D := T.cut o
  let leaf : Fin 1 → Fin D.components := fun _ => v
  let w := pantsLeafRoot D leaf 0
  have hL (i : Fin 1) : PantsLeafData D i (leaf i) := (Subsingleton.elim (0 : Fin 1) i) ▸ hv
  let V := pantsStarVertexEquiv D leaf hL (T.cut_connected o) 0
  have hV₁ : V (1 : Fin 2) = v := pantsStarVertexEquiv_succ D leaf hL (T.cut_connected o) 0 0
  have hGen := pantsCut_genus_root D leaf hL g (T.cut_connected o) 0 (T.cut_euler o)
  refine ⟨hGen,one_edge_leaf_and_root_boundary_count D v hv (T.cut_connected o),?_⟩
  dsimp only [conditionalComplementOrbitIntegral]
  apply congrArg (fun z : ℝ => T.coefficient o * ENNReal.ofReal z)
  apply setIntegral_congr_fun (simplex_measurable 1 B)
  intro x hx
  let L := activeBoundaryLengths hr s
  let f (c : Fin D.components) :=
    wpVolume G (D.genus c) (D.boundaryCount c) (markedLengths D L x c)
  have hVol : (∏ c, f c) = f w := by
    rw [← Equiv.prod_comp V f,Fin.prod_univ_two,hV₁]
    rw [show f v = 1 from planar_leaf_marked_volume_one D v hv L
      (activeBoundaryLengths_nonneg hr s hs) x hx.1,mul_one]
    rfl
  change ((∏ c, f c)/wpVolume G g N L)*(∏ i, x i) = f w/wpVolume G g N L*x 0
  rw [hVol,Fin.prod_univ_one]

/-- This cut is an ordered one-leaf star. The original coefficient has no
factor for interchanging the two prescribed old labels. -/
theorem fixed_pair_one_edge_coefficient (hg : 2 ≤ g) (o : T.Orbit g N 1)
    (v : Fin (T.cut o).components) (hv : PantsLeafData (T.cut o) 0 v) :
    T.coefficient o = 1 := by
  let leaf : Fin 1 → Fin (T.cut o).components := fun _ => v
  have hL (i : Fin 1) : PantsLeafData (T.cut o) i (leaf i) :=
    (Subsingleton.elim (0 : Fin 1) i) ▸ hv
  let I := pantsCutStarIso (T.cut o) leaf hL (T.cut_connected o) 0 g (T.cut_euler o)
  exact pantsStarOrbit_coefficient T hg ⟨o,pantsCutLabels (T.cut o) leaf hL,⟨I⟩⟩

/-- The two old ends are chosen before the orbit is varied. -/
def fixedPairOneEdgeOrbit (e : Fin 2 ↪ Fin N)
    (o : T.Orbit g N 1) : Prop :=
  ∃ v, PantsLeafData (T.cut o) 0 v ∧
    ∀ i : Fin 2, (T.cut o).cuspVertex (e i) = v

/-- With two specified original labels there is exactly one relative cut
shape in the actual marked orbit catalogue. -/
theorem fixed_pair_one_edge_orbit_unique (e : Fin 2 ↪ Fin N)
    (hg : 2 ≤ g) : ∃! o : T.Orbit g N 1, fixedPairOneEdgeOrbit T e o := by
  classical
  let b : (Fin 1 × Fin 2) ↪ Fin N :=
    ⟨fun p => e p.2, fun p q he => Prod.ext (Subsingleton.elim p.1 q.1) (e.injective he)⟩
  let f := sortPairEmbedding b
  let D := pantsCutGraph g N 1 f
  have hPair (i : Fin 2) : ∃ a : Fin 2, f.val (0,a) = e i := by
    let p := pairFlip (pairOrientation b) (0,i)
    have hp : p.1 = 0 := rfl
    refine ⟨p.2,?_⟩
    change b (pairFlip (pairOrientation b) (0,p.2)) = _
    rw [show (0,p.2) = p from Prod.ext hp.symm rfl, pairFlip_self]
    rfl
  let w : Fin D.components := (1 : Fin 2)
  have hCusp (i : Fin 2) : D.cuspVertex (e i) = w := by
    obtain ⟨a,ha⟩ := hPair i
    rw [←ha,pantsCutGraph_cusp_pair]
    rfl
  have hLeaf : PantsLeafData D 0 w := by
    refine ⟨by simp [D,w,pantsCutGraph], ?_, ?_, ?_⟩
    · have hSubset : Finset.univ.image e = D.cuspSet {w} := by
        ext j
        simp only [MulticurveCutData.cuspSet, Finset.mem_filter,Finset.mem_univ,
          true_and,Finset.mem_singleton,Finset.mem_image]
        constructor
        · rintro ⟨i,_,rfl⟩
          exact hCusp i
        · intro hj
          obtain ⟨a,ha⟩ := pantsStar_leaf_cusp_exists g N 1 f 0 j hj
          exact ⟨(pairFlip (pairOrientation b) (0,a)).2,ha⟩
      rw [←hSubset,Finset.card_image_of_injective _ e.injective]
      simp
    · ext i
      fin_cases i
      simp [D,w,pantsCutGraph,MulticurveCutData.internalEdges]
    · ext i
      fin_cases i
      simp [D,w,pantsCutGraph,MulticurveCutData.crossingEdges,Xor]
  obtain ⟨o,⟨I⟩⟩ := T.cut_realizes D (pantsStar_stable g N 1 f hg)
    (pantsStar_connected g N 1 f) (pantsStar_euler g N 1 f)
  let v := I.vertexEquiv w
  have hSingleton : I.vertices {w} = {v} := by simp [MulticurveCutData.Isomorphism.vertices,v]
  have hV : PantsLeafData (T.cut o) 0 v := by
    refine ⟨(I.genus_eq w).trans hLeaf.genus_zero,?_,?_,?_⟩
    · rw [←hSingleton,I.cuspSet_vertices]
      exact hLeaf.two_cusps
    · rw [←hSingleton,I.internalEdges_vertices]
      exact hLeaf.no_internal
    · rw [←hSingleton,I.crossingEdges_vertices]
      exact hLeaf.crossing
  refine ⟨o,⟨v,hV,fun i => (I.cusp_eq _).symm.trans (congrArg I.vertexEquiv (hCusp i))⟩,?_⟩
  rintro p ⟨vp,hvp,hLabels⟩
  let leaf : Fin 1 → Fin (T.cut p).components := fun _ => vp
  have hp (i : Fin 1) : PantsLeafData (T.cut p) i (leaf i) :=
    (Subsingleton.elim (0 : Fin 1) i) ▸ hvp
  have J := pantsCutStarIso (T.cut p) leaf hp (T.cut_connected p) 0 g (T.cut_euler p)
  have hSame : f = pantsCutLabels (T.cut p) leaf hp := by
    apply pantsLabels_eq_of_row_cover
    intro i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply pantsCutLabels_covers_leaf
    exact hLabels ((pairFlip (pairOrientation b) (0,j)).2)
  rw [←hSame] at J
  exact T.cut_classifies p o ⟨J.symm.trans I⟩

/-- The sum over the exact marked one-edge orbit is uniformly of order
`1/g`. The cost uses the original old lengths and the new-length simplex. -/
theorem fixed_pair_one_edge_conditional_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ {g N r : ℕ}, g₀ ≤ g →
      (N : ℝ) ≤ Real.sqrt (g : ℝ) →
      ∀ (hr : r ≤ N) (e : Fin 2 ↪ Fin N) (s : Fin r → ℝ) (S B : ℝ),
      0 ≤ S → 0 ≤ B → (∀ i, s i ∈ Set.Icc 0 S) →
      (∑ o ∈ Finset.univ.filter (fixedPairOneEdgeOrbit T (g:=g) e),
        conditionalComplementOrbitIntegral T o hr s B) ≤
      ENNReal.ofReal (Real.exp (r*S/2+B)*(1+B)^2*(C/(g:ℝ))) := by
  classical
  obtain ⟨A,hA,G₀,hRemoval⟩ := moving_edge_wp_cusp_removal_error G 1
  let C := (A+1)/(8*Real.pi^2)
  refine ⟨C,by dsimp only [C]; positivity,max 2 G₀,?_⟩
  intro g N r hg hN hr e s S B hS hB hs
  have hg₂ : 2 ≤ g := (le_max_left _ _).trans hg
  have hG₀ : G₀ ≤ g := (le_max_right _ _).trans hg
  have hg₁ : 1 ≤ (g : ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  have hz : 0 < (g : ℝ) := zero_lt_one.trans_le hg₁
  have hNr : 1 ≤ N := by
    have he := Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at he
    omega
  have hSq : 1 ≤ Real.sqrt (g : ℝ) := by simpa using Real.sqrt_le_sqrt hg₁
  have hRatio : cuspVolume G g (N-1)/cuspVolume G g N ≤ C/(g:ℝ) := by
    have h := hRemoval g hG₀ N hNr hN
    rw [pow_one, mul_div_assoc] at h
    have hUpper := (le_abs_self _).trans (h.trans (div_le_self hA.le hSq))
    apply (le_div_iff₀ hz).mpr
    have hp : 0 < (8*Real.pi^2 : ℝ) := by positivity
    apply (le_div_iff₀ hp).mpr
    linarith only [hUpper, show cuspVolume G g (N-1)/cuspVolume G g N*(g:ℝ)*
        (8*Real.pi^2) = (8*Real.pi^2*(g:ℝ))*(cuspVolume G g (N-1)/cuspVolume G g N) by ring]
  obtain ⟨o,⟨v,hv,hLabels⟩,hUnique⟩ := fixed_pair_one_edge_orbit_unique T e hg₂
  have hSet : Finset.univ.filter (fixedPairOneEdgeOrbit T e) = {o} := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨hUnique p,fun hp => hp ▸ ⟨v,hv,hLabels⟩⟩
  rw [hSet,Finset.sum_singleton]
  let D := T.cut o
  let leaf : Fin 1 → Fin D.components := fun _ => v
  let root := pantsLeafRoot D leaf 0
  have hL (i : Fin 1) : PantsLeafData D i (leaf i) :=
    (Subsingleton.elim (0 : Fin 1) i) ▸ hv
  let V := pantsStarVertexEquiv D leaf hL (T.cut_connected o) 0
  have hV₁ : V (1 : Fin 2) = v := pantsStarVertexEquiv_succ D leaf hL (T.cut_connected o) 0 0
  have hGen := pantsCut_genus_root D leaf hL g (T.cut_connected o) 0 (T.cut_euler o)
  have hBnd := one_edge_leaf_and_root_boundary_count D v hv (T.cut_connected o)
  have hPants : cuspVolume G (D.genus v) (D.boundaryCount v) = 1 := by
    have h := planar_leaf_marked_volume_one (G:=G) D v hv (fun _ => 0) (fun _ => le_rfl)
      (fun _ => 0) (fun _ => le_rfl)
    have he : markedLengths D (fun _ => 0) (fun _ => 0) v = fun _ => 0 := by
      funext j
      unfold markedLengths
      split <;> rfl
    rwa [he] at h
  have hVol : (∏ c, cuspVolume G (D.genus c) (D.boundaryCount c)) =
      cuspVolume G g (N-1) := by
    rw [← Equiv.prod_comp V (fun c => cuspVolume G (D.genus c) (D.boundaryCount c)),
      Fin.prod_univ_two,hV₁,hPants,mul_one]
    change cuspVolume G (D.genus root) (D.boundaryCount root) = _
    rw [hGen,hBnd]
  have hK := moving_edge_boundary_cost_K10 D G g r hr (by unfold Stable; omega)
    (T.cut_stable o) s S B hS hB hs
  dsimp only at hK
  rw [hVol] at hK
  unfold conditionalComplementOrbitIntegral
  dsimp only
  rw [fixed_pair_one_edge_coefficient T hg₂ o v hv,one_mul]
  exact ENNReal.ofReal_le_ofReal (hK.trans (mul_le_mul_of_nonneg_left hRatio (by positivity)))

/-- Fixing only one old end allows at most `N` second labels in the
one-edge case, giving the original `N/g` rate. -/
theorem fixed_old_end_one_edge_conditional_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ {g N r : ℕ}, g₀ ≤ g →
      (N : ℝ) ≤ Real.sqrt (g : ℝ) →
      ∀ (hr : r ≤ N) (a : Fin r) (s : Fin r → ℝ) (S B : ℝ),
      0 ≤ S → 0 ≤ B → (∀ i, s i ∈ Set.Icc 0 S) →
      (∑ o : T.Orbit g N 1, if (∃ v, PantsLeafData (T.cut o) 0 v ∧
          (T.cut o).cuspVertex (Fin.castLE hr a) = v)
        then conditionalComplementOrbitIntegral T o hr s B else 0) ≤
      ENNReal.ofReal (Real.exp (r*S/2+B)*(1+B)^2*(C*((N:ℝ)/(g:ℝ)))) := by
  classical
  obtain ⟨C,hC,G₀,hTwo⟩ := fixed_pair_one_edge_conditional_integral_le T
  refine ⟨C,hC,max 2 G₀,?_⟩
  intro g N r hg hN hr a s S B hS hB hs
  let i := Fin.castLE hr a
  let J := Finset.univ.filter (fun o : T.Orbit g N 1 =>
    ∃ v, PantsLeafData (T.cut o) 0 v ∧ (T.cut o).cuspVertex i = v)
  let F := fun o : T.Orbit g N 1 => conditionalComplementOrbitIntegral T o hr s B
  rw [←Finset.sum_filter]
  change (∑ o ∈ J, F o) ≤ _
  let ends (j : {j : Fin N // j ≠ i}) : Fin 2 ↪ Fin N :=
    ⟨fun k => if k = 0 then i else j.val, by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all
      · exact j.property h.symm
      · exact j.property h⟩
  have hPartner (o : {o // o ∈ J}) :
      ∃ j : {j : Fin N // j ≠ i}, fixedPairOneEdgeOrbit T (ends j) o.val := by
    obtain ⟨v,hv,hi⟩ := (Finset.mem_filter.mp o.property).2
    let U := (T.cut o.val).cuspSet {v}
    have ht : ∃ j ∈ U, j ≠ i := by
      by_contra! h
      have hSub : U ⊆ {i} := fun j hj => Finset.mem_singleton.mpr (h j hj)
      have hc := Finset.card_le_card hSub
      have hTwoEnds : U.card = 2 := hv.two_cusps
      rw [hTwoEnds,Finset.card_singleton] at hc
      omega
    obtain ⟨j,hj,hne⟩ := ht
    have hvj : (T.cut o.val).cuspVertex j = v := by
      simpa only [U,MulticurveCutData.cuspSet,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_singleton] using hj
    refine ⟨⟨j,hne⟩,v,hv,fun k => ?_⟩
    fin_cases k
    · exact hi
    · exact hvj
  let partner (o : {o // o ∈ J}) := (hPartner o).choose
  have hPair (o : {o // o ∈ J}) : fixedPairOneEdgeOrbit T (ends (partner o)) o.val :=
    (hPartner o).choose_spec
  have hInj : Function.Injective (fun o : {o // o ∈ J} => (partner o).val) := by
    intro o p h
    have h₂ : 2 ≤ g := (le_max_left _ _).trans hg
    have he : partner o = partner p := Subtype.ext h
    obtain ⟨q,_,hOne⟩ := fixed_pair_one_edge_orbit_unique T (ends (partner o)) h₂
    exact Subtype.ext ((hOne o.val (hPair o)).trans (hOne p.val (he ▸ hPair p)).symm)
  have hCard : J.card ≤ N := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hInj
  let E := Real.exp (r*S/2+B)*(1+B)^2
  have hBound (o : T.Orbit g N 1) (ho : o ∈ J) : F o ≤ ENNReal.ofReal (E*(C/(g:ℝ))) := by
    obtain ⟨j,hj⟩ := hPartner ⟨o,ho⟩
    have hm : o ∈ Finset.univ.filter (fixedPairOneEdgeOrbit T (ends j)) := by simp [hj]
    exact (Finset.single_le_sum (f := F) (fun _ _ => zero_le) hm).trans
      (hTwo ((le_max_right _ _).trans hg) hN hr (ends j) s S B hS hB hs)
  calc
    _ ≤ ∑ _o ∈ J, ENNReal.ofReal (E*(C/(g:ℝ))) := Finset.sum_le_sum hBound
    _ = (J.card : ℝ≥0∞)*ENNReal.ofReal (E*(C/(g:ℝ))) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (N : ℝ≥0∞)*ENNReal.ofReal (E*(C/(g:ℝ))) := by
      exact mul_le_mul' (Nat.cast_le.mpr hCard) le_rfl
    _ = _ := by
      rw [←ENNReal.ofReal_natCast N,←ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      congr 1
      dsimp only [E]
      ring

end WP.V5.Critical.DisjointPants
