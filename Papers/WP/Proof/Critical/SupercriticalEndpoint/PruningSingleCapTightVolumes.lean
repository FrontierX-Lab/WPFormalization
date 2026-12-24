import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSingleCapTightOrbits
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSingleCapVolumes
import Papers.WP.Proof.Marked.ExternalBoundaryPermutation

/-! The actual root and child WP volumes keep the outer cuff and the new
cut length attached to their original two boundary slots. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Finset
open scoped Classical BigOperators

namespace WP.V5.Stage1.PruningAttachment
open WP.External WP.RandomGeometry

universe u v w z
variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)

/-- The full protected length vector on the actual WP cap, with its original
outer cuff at zero and all k original cusp lengths zero. -/
def capProtectedLengths (k : ℕ) (L : ℝ) : Fin (k+1) → ℝ :=
  activeBoundaryLengths (show 1 ≤ k+1 by omega) (fun _ : Fin 1 => L)

private theorem capProtectedLengths_apply {k : ℕ} (L : ℝ) (i : Fin (k+1)) :
    capProtectedLengths k L i = if i = 0 then L else 0 := by
  unfold capProtectedLengths activeBoundaryLengths
  rw [Fin.sum_univ_one]
  have hzero : Fin.castLE (show 1 ≤ k+1 by omega) (0 : Fin 1) = (0 : Fin (k+1)) :=
    Fin.ext rfl
  rw [hzero]
  by_cases hi : i = 0 <;> simp [hi,eq_comm]

private theorem markedVolume_reindex (g n m : ℕ) (V : Fin m → ℝ) (e : Fin n ≃ Fin m)
    (hs : Stable g n) (hV : ∀ j, 0 ≤ V j) :
    wpVolume G g n (V ∘ e) = wpVolume G g m V := by
  change wpVolume G g n (fun i => V (e i)) = _
  have hn : n = m := by simpa using Fintype.card_congr e
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hs (fun i => hV (e i)),
    Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (hn ▸ hs) hV]
  exact boundaryVolumeModel_reindex P g n m V e

private theorem markedVolume_eq_active (g n r : ℕ) (hr : r ≤ n) (hs : Stable g n)
    (V : Fin r → ℝ) (hV : ∀ i, 0 ≤ V i) (indices : Fin r → Fin n)
    (hI : Function.Injective indices) :
    wpVolume G g n (fun i => ∑ j, if indices j = i then V j else 0) =
      wpVolume G g n (activeBoundaryLengths hr V) := by
  have hcast : Function.Injective (Fin.castLE hr) := by
    intro a b h
    exact Fin.ext (congrArg (fun i : Fin n => i.val) h)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hr) indices hcast hI
  let f : Fin n → ℝ := fun i => ∑ j, if indices j = i then V j else 0
  have hF : f ∘ e = activeBoundaryLengths hr V := by
    funext i
    change (∑ j, if indices j = e i then V j else 0) = _
    unfold activeBoundaryLengths
    simp_rw [← he, e.injective.eq_iff]
  have hf (i : Fin n) : 0 ≤ f i := by
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact hV j
    · exact le_rfl
  rw [← hF]
  exact (markedVolume_reindex G g n n f e hs hf).symm

private theorem protectedLengths_reindex {n r : ℕ} {D E : MulticurveCutData n r}
    (f : D.Isomorphism E) (L : Fin n → ℝ) (x : Fin r → ℝ) (c : Fin D.components) :
    E.tightProtectedLengths L x (f.vertexEquiv c) ∘ f.boundaryIndexEquiv c =
      D.tightProtectedLengths L x c := by
  funext i
  have hi : (Fintype.equivFin (E.Boundary (f.vertexEquiv c))).symm
      (f.boundaryIndexEquiv c i) =
        f.boundaryEquiv c ((Fintype.equivFin (D.Boundary c)).symm i) :=
    (Fintype.equivFin (E.Boundary (f.vertexEquiv c))).symm_apply_apply _
  simp only [Function.comp_apply, MulticurveCutData.tightProtectedLengths, hi]
  generalize (Fintype.equivFin (D.Boundary c)).symm i = b
  cases b <;> rfl

private theorem protectedLengths_nonneg {n r : ℕ} (D : MulticurveCutData n r)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i)
    (c : Fin D.components) (i : Fin (D.boundaryCount c)) :
    0 ≤ D.tightProtectedLengths L x c i := by
  unfold MulticurveCutData.tightProtectedLengths
  split
  · exact hL _
  · exact hx _

private theorem protectedVolumeProduct_iso {n r : ℕ} {D E : MulticurveCutData n r}
    (f : D.Isomorphism E) (hD : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∏ c, wpVolume G (D.genus c) (D.boundaryCount c) (D.tightProtectedLengths L x c)) =
      ∏ c, wpVolume G (E.genus c) (E.boundaryCount c) (E.tightProtectedLengths L x c) := by
  rw [← Equiv.prod_comp f.vertexEquiv]
  apply Finset.prod_congr rfl
  intro c _
  rw [f.genus_eq, ← protectedLengths_reindex f L x c]
  exact markedVolume_reindex G (D.genus c) _ _ _ (f.boundaryIndexEquiv c) (hD c)
    (protectedLengths_nonneg E L hL x hx _)

private def capRootLengthIndex {k : ℕ} (S : Finset (Fin k)) :
    Fin 2 → Fin ((capSingleCutData S).boundaryCount 0) :=
  let D := capSingleCutData S
  let e := Fintype.equivFin (D.Boundary 0)
  ![e (Sum.inl ⟨0,rfl⟩),e (Sum.inr ⟨(0,0),rfl⟩)]

private theorem capRootLengthIndex_injective {k : ℕ} (S : Finset (Fin k)) :
    Function.Injective (capRootLengthIndex S) := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (Sum.inl_ne_inr
      ((Fintype.equivFin ((capSingleCutData S).Boundary 0)).injective h))
  · exact False.elim (Sum.inr_ne_inl
      ((Fintype.equivFin ((capSingleCutData S).Boundary 0)).injective h))
  · rfl

private theorem protectedLengths_at_boundary {n r : ℕ} (D : MulticurveCutData n r)
    (L : Fin n → ℝ) (x : Fin r → ℝ) (c : Fin D.components) (b : D.Boundary c) :
    D.tightProtectedLengths L x c (Fintype.equivFin (D.Boundary c) b) =
      Sum.elim (fun j => L j.val) (fun j => x j.val.1) b := by
  unfold MulticurveCutData.tightProtectedLengths
  rw [Equiv.symm_apply_apply]
  cases b <;> rfl

private theorem capRootLengths_eq {k : ℕ} (S : Finset (Fin k)) (L t : ℝ) :
    (capSingleCutData S).tightProtectedLengths (capProtectedLengths k L) (fun _ => t) 0 =
      fun i => ∑ j, if capRootLengthIndex S j = i then ![L,t] j else 0 := by
  let D := capSingleCutData S
  let e := Fintype.equivFin (D.Boundary 0)
  let outer : D.Boundary 0 := Sum.inl ⟨0,rfl⟩
  let inner : D.Boundary 0 := Sum.inr ⟨(0,0),rfl⟩
  have hOut : capRootLengthIndex S 0 = e outer := rfl
  have hIn : capRootLengthIndex S 1 = e inner := rfl
  funext i
  obtain ⟨b,rfl⟩ := e.surjective i
  have hB := protectedLengths_at_boundary D (capProtectedLengths k L) (fun _ => t) 0 b
  change (capSingleCutData S).tightProtectedLengths (capProtectedLengths k L)
    (fun _ => t) 0 (e b) = _ at hB
  rw [hB, Fin.sum_univ_two, hOut,hIn]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  cases b with
  | inl j =>
    have hj : outer = Sum.inl j ↔ j.val = 0 := by
      change Sum.inl (⟨0,rfl⟩ : {a : Fin (k+1) // D.cuspVertex a = 0}) = Sum.inl j ↔ j.val = 0
      rw [Sum.inl.injEq, Subtype.ext_iff]
      exact eq_comm
    have hEq : e outer = e (Sum.inl j) ↔ j.val = 0 := e.injective.eq_iff.trans hj
    have hn : e inner ≠ e (Sum.inl j) := e.injective.ne Sum.inr_ne_inl
    simp [Sum.elim,capProtectedLengths_apply,hEq,hn]
  | inr j =>
    have hj : j.val = (0,0) := Prod.ext (Subsingleton.elim _ _) j.property
    have hEq : inner = Sum.inr j := congrArg Sum.inr (Subtype.ext hj.symm)
    have hn : e outer ≠ e (Sum.inr j) := e.injective.ne Sum.inl_ne_inr
    simp [Sum.elim,congrArg e hEq,hn]


private def capLeafLengthIndex {k : ℕ} (S : Finset (Fin k)) :
    Fin 1 → Fin ((capSingleCutData S).boundaryCount 1) :=
  fun _ => (Fintype.equivFin ((capSingleCutData S).Boundary 1))
    (Sum.inr ⟨(0,1),rfl⟩)

private theorem capLeafLengths_eq {k : ℕ} (S : Finset (Fin k)) (L t : ℝ) :
    (capSingleCutData S).tightProtectedLengths (capProtectedLengths k L) (fun _ => t) 1 =
      fun i => ∑ j, if capLeafLengthIndex S j = i then (fun _ : Fin 1 => t) j else 0 := by
  let D := capSingleCutData S
  let e := Fintype.equivFin (D.Boundary 1)
  let inner : D.Boundary 1 := Sum.inr ⟨(0,1),rfl⟩
  have hIn : capLeafLengthIndex S 0 = e inner := rfl
  funext i
  obtain ⟨b,rfl⟩ := e.surjective i
  have hB := protectedLengths_at_boundary D (capProtectedLengths k L) (fun _ => t) 1 b
  change (capSingleCutData S).tightProtectedLengths (capProtectedLengths k L)
    (fun _ => t) 1 (e b) = _ at hB
  rw [hB,Fin.sum_univ_one,hIn]
  cases b with
  | inl j =>
    have hj : j.val ≠ 0 := by
      intro h
      have hp := j.property
      rw [h] at hp
      exact (by decide : (0 : Fin 2) ≠ 1) hp
    have hn : e inner ≠ e (Sum.inl j) := e.injective.ne Sum.inr_ne_inl
    simp [Sum.elim,capProtectedLengths_apply,hj,hn]
  | inr j =>
    have hj : j.val = (0,1) := Prod.ext (Subsingleton.elim _ _) j.property
    have hEq : inner = Sum.inr j := congrArg Sum.inr (Subtype.ext hj.symm)
    simp [Sum.elim,congrArg e hEq]


private theorem markedVolume_active_congr {a b r : ℕ} (h : a = b)
    (ha : r ≤ a) (hb : r ≤ b) (V : Fin r → ℝ) :
    wpVolume G 0 a (activeBoundaryLengths ha V) =
      wpVolume G 0 b (activeBoundaryLengths hb V) := by
  subst b
  rfl

/-- The two original cut volumes of a protected cap orbit, in the physical
length order used by the printed genus-zero allocation estimate. -/
theorem capOrbit_protected_volumeProduct
    {T : TightRegions G} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {Q : TightGeodesicGeometry G T H} (A : TightMulticurveTopology.{u,v,w,z} G T H Q)
    {k : ℕ} (o : CapSeparatingOrbit A k) (L t : ℝ) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    let l := (cutLeafLabels A o).card
    (∏ c, wpVolume G ((A.cut o.val).genus c) ((A.cut o.val).boundaryCount c)
      ((A.cut o.val).tightProtectedLengths (capProtectedLengths k L) (fun _ => t) c)) =
      wpVolume G 0 (k-l+2) (activeBoundaryLengths (show 2 ≤ k-l+2 by omega) ![L,t]) *
      wpVolume G 0 (l+1) (activeBoundaryLengths (show 1 ≤ l+1 by omega) (fun _ : Fin 1 => t)) := by
  dsimp only
  let S := cutLeafLabels A o
  let D := capSingleCutData S
  let f := (capOrbit_cut_isomorphic A o).some
  have hRoot : Stable 0 (D.boundaryCount 0) := by
    have hh := A.cut_stable o.val (f.vertexEquiv.symm 0)
    rw [f.boundaryCount_eq, f.vertexEquiv.apply_symm_apply] at hh
    have he := f.genus_eq (f.vertexEquiv.symm 0)
    change 0 = (A.cut o.val).genus (f.vertexEquiv.symm 0) at he
    rwa [← he] at hh
  have hLeaf : Stable 0 (D.boundaryCount 1) := by
    have hh := A.cut_stable o.val (f.vertexEquiv.symm 1)
    rw [f.boundaryCount_eq, f.vertexEquiv.apply_symm_apply] at hh
    have he := f.genus_eq (f.vertexEquiv.symm 1)
    change 0 = (A.cut o.val).genus (f.vertexEquiv.symm 1) at he
    rwa [← he] at hh
  have hRootCount := (capSingleCutData_boundaries S).1
  have hLeafCount := (capSingleCutData_boundaries S).2
  have hR : 2 ≤ D.boundaryCount 0 := by
    change 2 ≤ (capSingleCutData S).boundaryCount 0
    rw [hRootCount]
    omega
  have hC : 1 ≤ D.boundaryCount 1 := by
    change 1 ≤ (capSingleCutData S).boundaryCount 1
    rw [hLeafCount]
    omega
  have hV (i : Fin 2) : 0 ≤ ![L,t] i := by
    fin_cases i
    · exact hL
    · exact ht
  have hP := protectedVolumeProduct_iso G f (A.cut_stable o.val) (capProtectedLengths k L)
    (fun i => by rw [capProtectedLengths_apply]; split_ifs; assumption; exact le_rfl)
    (fun _ => t) (fun _ => ht)
  rw [hP, Fin.prod_univ_two]
  change wpVolume G 0 (D.boundaryCount 0)
        (D.tightProtectedLengths (capProtectedLengths k L) (fun _ => t) 0) *
      wpVolume G 0 (D.boundaryCount 1)
        (D.tightProtectedLengths (capProtectedLengths k L) (fun _ => t) 1) = _
  rw [capRootLengths_eq S L t, capLeafLengths_eq S L t]
  rw [markedVolume_eq_active G 0 _ 2 hR hRoot ![L,t] hV _ (capRootLengthIndex_injective S),
    markedVolume_eq_active G 0 _ 1 hC hLeaf (fun _ => t) (fun _ => ht) _
      (fun _ _ _ => Subsingleton.elim _ _)]
  rw [markedVolume_active_congr G hRootCount hR _ ![L,t],
    markedVolume_active_congr G hLeafCount hC _ (fun _ => t)]

end WP.V5.Stage1.PruningAttachment
