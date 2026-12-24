import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSingleCapVolumes
import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarOrbits.Allocation
import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsStarVolume

/-! The exact positive boundary factors of the original nested cap cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Classical
universe u v w z

namespace WP.V5.Stage1.PruningAttachment
open WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.Stage1.RootedClasses
open WP.V5.CoefficientsVolume.Continuation

private theorem active_lengths_eq_append {d a : ℕ} (x : Fin d → ℝ) :
    activeBoundaryLengths (show d ≤ d+a by omega) x = Fin.append x (fun _ : Fin a => 0) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    exact activeBoundaryLengths_apply _ x j
  · intro j
    rw [Fin.append_right]
    apply activeBoundaryLengths_eq_zero
    simp

private theorem cut_piece_volume_active_lengths {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {n r : ℕ} (D : MulticurveCutData n r)
    (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e) (c : Fin D.components)
    {a d : ℕ} (cusps : Fin a ≃ {i : Fin n // D.cuspVertex i = c})
    (sides : Fin d ≃ {e : Fin r × Fin 2 // D.edgeVertex e = c})
    (hs : Stable (D.genus c) (D.boundaryCount c)) :
    wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c) =
      wpVolume G (D.genus c) (a+d)
        (activeBoundaryLengths (show d ≤ a+d by omega) (fun j => x (sides j).val.1)) := by
  let B := D.Boundary c
  let eB : B ≃ Fin (D.boundaryCount c) := Fintype.equivFin B
  let one : Fin (d+a) ≃ Fin (D.boundaryCount c) :=
    finSumFinEquiv.symm.trans (((Equiv.sumCongr sides cusps).trans (Equiv.sumComm _ _)).trans eB)
  let v : Fin d → ℝ := fun j => x (sides j).val.1
  have hActive : ∀ i, activeBoundaryLengths (show d ≤ a+d by omega) v
      ((finCongr (Nat.add_comm d a)) i) = activeBoundaryLengths (show d ≤ d+a by omega) v i := by
    intro i
    unfold activeBoundaryLengths
    congr 1
    funext j
    have h : Fin.castLE (show d ≤ a+d by omega) j = finCongr (Nat.add_comm d a) i ↔
        Fin.castLE (show d ≤ d+a by omega) j = i := by
      simp [Fin.ext_iff]
    simp only [h]
  let e : Fin (a+d) ≃ Fin (D.boundaryCount c) := (finCongr (Nat.add_comm d a)).symm.trans one
  have hLen (i : Fin (d+a)) : D.boundaryLengths x c (one i) =
      activeBoundaryLengths (show d ≤ d+a by omega) v i := by
    let value : B → ℝ := Sum.elim (fun _ => 0) (fun e => x e.val.1)
    have heval (b : B) : D.boundaryLengths x c (eB b) = value b := by
      exact (pants_boundaryLengths_eq_sumElim D x c (eB b)).trans
        (congrArg value (eB.symm_apply_apply b))
    rw [active_lengths_eq_append]
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      have hOne : one (Fin.castAdd a j) = eB (Sum.inr (sides j)) := by
        simp only [one, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumComm_apply]
        rfl
      rw [hOne, heval]
      rfl
    · intro j
      rw [Fin.append_right]
      have hOne : one (Fin.natAdd d j) = eB (Sum.inl (cusps j)) := by
        simp only [one, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumComm_apply]
        rfl
      rw [hOne, heval]
      rfl
  have hVec : D.boundaryLengths x c ∘ e =
      activeBoundaryLengths (show d ≤ a+d by omega) v := by
    funext j
    obtain ⟨j,rfl⟩ := (finCongr (Nat.add_comm d a)).surjective j
    change D.boundaryLengths x c
      (one ((finCongr (Nat.add_comm d a)).symm ((finCongr (Nat.add_comm d a)) j))) = _
    rw [Equiv.symm_apply_apply, hLen, hActive]
  have hs' : Stable (D.genus c) (a+d) := by
    have h : a+d = D.boundaryCount c := Fintype.card_fin _ |>.symm |>.trans
      ((Fintype.card_congr e).trans (Fintype.card_fin _))
    simpa only [h] using hs
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hs (D.boundaryLengths_nonneg x hx c),
    Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hs'
      (activeBoundaryLengths_nonneg _ v (fun j => hx (sides j).val.1))]
  rw [← hVec]
  exact (boundaryVolumeModel_reindex P _ _ _ _ e).symm

private def outerRootHalfSides :
    Fin 1 ≃ {e : Fin 2 × Fin 2 // pathSkeleton.edgeVertex e = (0 : Fin 3)} :=
  Equiv.ofBijective (fun _ => ⟨(0,0),rfl⟩) (by
    constructor
    · intro i j _
      exact Subsingleton.elim i j
    · rintro ⟨⟨e,j⟩,h⟩
      refine ⟨0, Subtype.ext ?_⟩
      fin_cases e <;> fin_cases j <;> first | rfl | exact (by cases h))

private def middleHalfSides :
    Fin 2 ≃ {e : Fin 2 × Fin 2 // pathSkeleton.edgeVertex e = (1 : Fin 3)} :=
  Equiv.ofBijective (fun i => ⟨(i,i.rev), by fin_cases i <;> rfl⟩) (by
    constructor
    · intro i j h
      exact congrArg (fun q => q.val.1) h
    · rintro ⟨⟨e,j⟩,h⟩
      refine ⟨e, Subtype.ext ?_⟩
      fin_cases e <;> fin_cases j <;> first | rfl | exact (by cases h))

private def innerLeafHalfSides :
    Fin 1 ≃ {e : Fin 2 × Fin 2 // pathSkeleton.edgeVertex e = (2 : Fin 3)} :=
  Equiv.ofBijective (fun _ => ⟨(1,1),rfl⟩) (by
    constructor
    · intro i j _
      exact Subsingleton.elim i j
    · rintro ⟨⟨e,j⟩,h⟩
      refine ⟨0, Subtype.ext ?_⟩
      fin_cases e <;> fin_cases j <;> first | rfl | exact (by cases h))

private theorem path_boundary_lengths_middle (x : Fin 2 → ℝ) :
    (fun i => x (middleHalfSides i).val.1) = ![x 0,x 1] := by
  funext i
  fin_cases i <;> rfl

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n : ℕ}

/-- The three factors of the same actual two-cut orbit, with the inherited
outer length on the root and middle components and the internal length
on the middle and far components. Both lengths stay literal. -/
theorem actual_nested_cap_positive_volume_factors (a l : ℕ)
    (o : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g := g) (n := n))
    (ho : o ∈ rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (cuspNumbers n a l))
    (x : Fin 2 → ℝ) (hx : ∀ e, 0 ≤ x e) :
    (T.cut o.val).volumeProduct G x =
      wpVolume G g (n-a-l+1) (activeBoundaryLengths (by omega) (fun _ : Fin 1 => x 0)) *
      wpVolume G 0 (a+2) (activeBoundaryLengths (by omega) ![x 0,x 1]) *
      wpVolume G 0 (l+1) (activeBoundaryLengths (by omega) (fun _ : Fin 1 => x 1)) := by
  let σ := selectedCusps T pathSkeleton planarVertices (fun _ => 0) o
  let D := pathSkeleton.cutData (rootGenus g) σ
  have hC : ∀ i, cutCuspHistogram σ i = cuspNumbers n a l i := by
    have hr : ∀ i ∈ planarVertices, cutCuspHistogram σ i = cuspNumbers n a l i :=
      (Finset.mem_filter.mp ho).2
    exact cusp_histogram_determined _ (by simpa [cuspNumbers] using hr 1 (by simp [planarVertices]))
      (by simpa [cuspNumbers] using hr 2 (by simp [planarVertices]))
  have hStable : ∀ c, Stable (D.genus c) (D.boundaryCount c) := by
    have h := selectedAllocation_stable T pathSkeleton planarVertices (fun _ => 0) o
    rw [selected_genus T o] at h
    exact h
  let cusps (c : Fin 3) : Fin (cuspNumbers n a l c) ≃ {i : Fin n // D.cuspVertex i = c} :=
    (finCongr (show cuspNumbers n a l c = Fintype.card {i : Fin n // σ i = c} from
      (hC c).symm.trans (cutCuspHistogram_eq_card σ c))).trans (Fintype.equivFin _).symm
  have hRoot := cut_piece_volume_active_lengths G D x hx (0 : Fin 3) (cusps 0) outerRootHalfSides (hStable (0 : Fin 3))
  have hMiddle := cut_piece_volume_active_lengths G D x hx (1 : Fin 3) (cusps 1) middleHalfSides (hStable (1 : Fin 3))
  have hLeaf := cut_piece_volume_active_lengths G D x hx (2 : Fin 3) (cusps 2) innerLeafHalfSides (hStable (2 : Fin 3))
  rw [selected_volume_eq T _ _ _ o x hx, selected_genus T o]
  change (∏ c : Fin 3, wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c)) = _
  rw [Fin.prod_univ_three, hRoot, hMiddle, hLeaf]
  change wpVolume G g (n-a-l+1) (activeBoundaryLengths (by omega) (fun _ : Fin 1 => x 0)) *
      wpVolume G 0 (a+2) (activeBoundaryLengths (by omega) (fun j => x (middleHalfSides j).val.1)) *
      wpVolume G 0 (l+1) (activeBoundaryLengths (by omega) (fun _ : Fin 1 => x 1)) = _
  rw [path_boundary_lengths_middle x]

/-- The one-cut WP density without the twist Jacobian. Thus the
conditioning variable remains the length of the original outer cuff. -/
def outerCapVolumeDensity (g n k : ℕ) (L : ℝ) : ℝ :=
  (Nat.choose n k : ℝ) *
    wpVolume G g (n-k+1) (activeBoundaryLengths (by omega) (fun _ : Fin 1 => L)) *
    wpVolume G 0 (k+1) (activeBoundaryLengths (by omega) (fun _ : Fin 1 => L)) /
    cuspVolume G g n

set_option maxHeartbeats 500000 in
/-- The two-cut orbit sum is bounded by the exact outer-cap density
times the fixed-boundary allocation ratio. The middle volume keeps the
original outer boundary, and the factorization uses its actual length. -/
theorem actual_nested_cap_volume_density_le (a l : ℕ)
    (hl : 2 ≤ l) (hal : a+l ≤ n)
    (x : Fin 2 → ℝ) (hx : ∀ e, 0 ≤ x e) :
    (∑ o ∈ rootedClassSet T pathSkeleton planarVertices (fun _ => 0)
        (cuspNumbers n a l) (g := g) (n := n), (T.cut o.val).volumeProduct G x) /
      cuspVolume G g n ≤
        outerCapVolumeDensity (G := G) g n (a+l) (x 0) *
          planarCapWPAllocationRatio G a l (x 0) (x 1) := by
  let J := rootedClassSet T pathSkeleton planarVertices (fun _ => 0)
    (cuspNumbers n a l) (g := g) (n := n)
  let root := wpVolume G g (n-(a+l)+1)
    (activeBoundaryLengths (show 1 ≤ n-(a+l)+1 by omega) (fun _ : Fin 1 => x 0))
  let mid := wpVolume G 0 (a+2)
    (activeBoundaryLengths (show 2 ≤ a+2 by omega) ![x 0,x 1])
  let child := wpVolume G 0 (l+1)
    (activeBoundaryLengths (show 1 ≤ l+1 by omega) (fun _ : Fin 1 => x 1))
  let L := activeBoundaryLengths (show 1 ≤ a+l+1 by omega) (fun _ : Fin 1 => x 0)
  let cap := wpVolume G 0 (a+l+1) L
  have hCap : 0 < cap := by
    have hst : Stable 0 (a+l+1) := by unfold Stable; omega
    have hC := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 (a+l+1) hst (by omega)
    have hratio := (geometric_boundary_majorant_nonempty P G 0 (a+l+1) hst (by omega) L
      (activeBoundaryLengths_nonneg _ _ (fun _ => hx 0))).1
    exact hC.trans_le (by simpa only [one_mul] using (le_div_iff₀ hC).mp hratio)
  have hCount : (J.card : ℝ) ≤ (Nat.choose n (a+l) : ℝ) * (Nat.choose (a+l) a : ℝ) := by
    have hChoose : (a+l).choose a = (a+l).choose l := by
      simpa only [Nat.add_sub_cancel_right] using Nat.choose_symm (show l ≤ a+l by omega)
    rw [hChoose]
    exact original_nested_class_count_upper T (g := g) a l hal
  have hVol (o) (ho : o ∈ J) : (T.cut o.val).volumeProduct G x = root*mid*child := by
    have hR := congrArg (fun j : ℕ => wpVolume G g (j+1)
      (activeBoundaryLengths (show 1 ≤ j+1 by omega) (fun _ : Fin 1 => x 0)))
      (show n-a-l = n-(a+l) by omega)
    exact (actual_nested_cap_positive_volume_factors T a l o ho x hx).trans
      (congrArg (fun v : ℝ => v*mid*child) hR)
  have hSum : (∑ o ∈ J, (T.cut o.val).volumeProduct G x) = (J.card : ℝ) * (root*mid*child) := by
    rw [Finset.sum_congr rfl hVol, Finset.sum_const, nsmul_eq_mul]
  rw [hSum]
  have hNonneg : 0 ≤ root*mid*child := by
    exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  calc
    _ ≤ (Nat.choose n (a+l) : ℝ) * (Nat.choose (a+l) a : ℝ) * (root*mid*child) /
        cuspVolume G g n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCount hNonneg) ENNReal.toReal_nonneg
    _ = _ := by
      change (Nat.choose n (a+l) : ℝ) * (Nat.choose (a+l) a : ℝ) * (root*mid*child) /
        cuspVolume G g n =
        ((Nat.choose n (a+l) : ℝ) * root * cap / cuspVolume G g n) *
          ((Nat.choose (a+l) a : ℝ) * mid * child / cap)
      simp only [div_eq_mul_inv]
      calc
        _ = ((Nat.choose n (a+l) : ℝ) * root * (cuspVolume G g n)⁻¹ *
            ((Nat.choose (a+l) a : ℝ) * mid * child)) * (cap*cap⁻¹) := by
          rw [mul_inv_cancel₀ hCap.ne', mul_one]
          ring
        _ = _ := by ring

end WP.V5.Stage1.PruningAttachment
