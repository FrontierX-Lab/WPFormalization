import Papers.WP.Proof.Tight.JointTightTopology
import Papers.WP.Proof.Tight.JointTightCutKernel
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRankZeroCut

/-! The empty cut has one tight test on the original surface.  Its two
boundary orderings are independent permutations of the old protected and
free labels.  Both are retained in the WP normalization. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssignedZero
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

open TightTopology TightGeometry

variable {p n q m g : ℕ}

section Labels
variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val n) (e : Fin m ≃ Fin n)
  (he : ∀ i, (e i).val < p ↔ i.val < q)

include he in
theorem project (a b : ReferenceUnorientedWord R) :
    CuspDefect.projection (CuspMask.rename P e) q a =
        CuspDefect.projection (CuspMask.rename P e) q b ↔
      CuspDefect.projection P p a = CuspDefect.projection P p b := by
  let U := CuspMask.rename P e
  let f := MonoidHom.id (Deck R.val)
  have hf (w : ReferenceUnorientedWord R) : CuspTransfer.send f w = w := by
    induction w using Quot.ind with
    | _ a => rfl
  have h₁ (i : Fin m) (hi : q ≤ i.val) : word P p (f (U.generator i)) = word P p 1 :=
    (word_one _ _ _).mpr (Subgroup.subset_normalClosure
      ⟨e i, le_of_not_gt (mt (he i).mp (not_lt.mpr hi)), rfl⟩)
  have h₂ (i : Fin n) (hi : p ≤ i.val) : word U q (f (P.generator i)) = word U q 1 := by
    have hj : q ≤ (e.symm i).val := by
      by_contra! h
      have hx := (he _).mpr h
      rw [e.apply_symm_apply] at hx
      exact hx.not_ge hi
    refine (word_one _ _ _).mpr (Subgroup.subset_normalClosure ⟨e.symm i,hj,?_⟩)
    exact congrArg P.generator (e.apply_symm_apply i)
  constructor
  · intro h
    simpa only [hf] using CuspTransfer.descend f q p h₁ h
  · intro h
    simpa only [hf] using CuspTransfer.descend f p q h₂ h

include he in
theorem reorder {A : Fin n → ℝ} (x : MarkedClass P A) :
    TightCutKernel.test e q x ↔ TightCutKernel.test (Equiv.refl _) p x := by
  constructor
  · intro h i hi c hc hl
    have hb : (e.symm i).val < q := (he _).mp (by rwa [e.apply_symm_apply])
    have h' := h (e.symm i) hb c
    rw [e.apply_symm_apply] at h'
    exact h' ((project P e he _ _).mpr hc) hl
  · intro h i hi c hc hl
    exact h (e i) ((he _).mpr hi) c ((project P e he _ _).mp hc) hl

end Labels

theorem rearrange (hs : Stable g p) (L : Fin p → ℝ) (K : Fin n → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hK : ∀ i, 0 ≤ K i) (u : Fin q ≃ Fin p) (v : Fin m ≃ Fin n) :
    tightVolume jointTightRegions g q m (L ∘ u) (K ∘ v) =
    tightVolume jointTightRegions g p n L K := by
  let e : Fin (q + m) ≃ Fin (p + n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr u v).trans finSumFinEquiv)
  have el (i : Fin q) : e (i.castAdd m) = (u i).castAdd n := by
    unfold e
    rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
    rfl
  have er (i : Fin m) : e (i.natAdd q) = (v i).natAdd p := by
    unfold e
    rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
    rfl
  have he (i : Fin (q + m)) : (e i).val < p ↔ i.val < q := by
    induction i using Fin.addCases with
    | left i => rw [el]; simp
    | right i => rw [er]; simp
  have had : Fin.append L K ∘ e = Fin.append (L ∘ u) (K ∘ v) := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [comp_apply, el, Fin.append_left, Fin.append_left]; rfl
    | right i => rw [comp_apply, er, Fin.append_right, Fin.append_right]; rfl
  have hn : Stable g (p + n) := by unfold Stable at *; omega
  have hA (i) : 0 ≤ Fin.append L K i := by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hL i
    | right i => rw [Fin.append_right]; exact hK i
  rw [← (TightCutKernel.measure_region _ hn hA _ _ e had).2, tightVolume,
    TightCutKernel.region_eq]
  have hreg : TightCutKernel.region (g := g) (Fin.append L K) e q =
      TightCutKernel.region (g := g) (Fin.append L K) (Equiv.refl _) p := by
    ext X
    exact reorder _ e he _
  rw [hreg]
  rfl

section Empty
local notation "D₀" => emptyCutDescriptor g p
variable (g p)

def first : (D₀).Boundary (0 : Fin 1) ≃ Fin p where
  toFun
    | .inl i => i.val
    | .inr e => e.val.1.elim0
  invFun i := .inl ⟨i,rfl⟩
  left_inv := by
    rintro (i | e)
    · exact rfl
    exact e.val.1.elim0
  right_inv _ := rfl

def last (a : Fin n → Fin 1) : {i : Fin n // a i = 0} ≃ Fin n where
  toFun := Subtype.val
  invFun i := ⟨i,Subsingleton.elim _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {g p}

theorem empty_kernel (hs : Stable g p) (L : Fin p → ℝ) (K : Fin n → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hK : ∀ i, 0 ≤ K i) (x : Fin 0 → ℝ) :
    (D₀).tightCutKernel jointTightRegions L K x =
      tightVolume jointTightRegions g p n L K := by
  let a : Fin n → Fin 1 := fun _ => 0
  let u := (Fintype.equivFin ((D₀).Boundary (0 : Fin 1))).symm.trans (first p g)
  let v := (Fintype.equivFin {i : Fin n // a i = 0}).symm.trans (last a)
  have hu : (D₀).tightProtectedLengths L x (0 : Fin 1) = L ∘ u := by
    funext i
    unfold MulticurveCutData.tightProtectedLengths u
    rw [comp_apply, Equiv.trans_apply]
    cases (Fintype.equivFin ((D₀).Boundary (0 : Fin 1))).symm i with
    | inl b => rfl
    | inr e => exact e.val.1.elim0
  have hv : (D₀).assignedLengths a K (0 : Fin 1) = K ∘ v := rfl
  unfold MulticurveCutData.tightCutKernel
  erw [Finset.sum_eq_single a]
  · change (∏ c : Fin 1, tightVolume jointTightRegions g ((D₀).boundaryCount c)
      ((D₀).assignedCount a c) ((D₀).tightProtectedLengths L x c)
      ((D₀).assignedLengths a K c)) = _
    rw [Fin.prod_univ_one, hu, hv]
    exact rearrange hs L K hL hK u v
  · intro b _ h
    exact (h (Subsingleton.elim (α := Fin n → Fin 1) _ _)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

end Empty

variable (o : topology.Orbit g p 0) (hs : Stable g p) (L : Fin p → ℝ) (K : Fin n → ℝ)

theorem descriptor : topology.cut o = emptyCutDescriptor g p :=
  eq_emptyCutDescriptor _ (topology.cut_connected o) (topology.cut_euler o)

include hs in
theorem orbit (F : (Fin 0 → ℝ) → ℝ≥0∞) (X : TightSurface jointGeometry g p n L K) :
    topology.orbitSum o F X = F 0 := by
  classical
  let γ : Fin 0 → geodesics.Geodesic g p n L K X := Fin.elim0
  have hg : geodesics.GoodTuple γ :=
    ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  obtain ⟨a,ha,_⟩ := topology.orbit_partition X γ hs hg
  have he : a = o := topology.cut_classifies a o (by
    rw [descriptor a, descriptor o]
    exact ⟨MulticurveCutData.Isomorphism.refl _⟩)
  subst a
  unfold TightMulticurveTopology.orbitSum
  rw [tsum_eq_single γ]
  · rw [ite_eq_left ha]
    exact congrArg F (Subsingleton.elim _ _)
  · intro b hb
    exact (hb (Subsingleton.elim _ _)).elim

include hs in
theorem integral (hL : ∀ i, 0 ≤ L i) (hK : ∀ i, 0 ≤ K i)
    (F : (Fin 0 → ℝ) → ℝ≥0∞) :
    (∫⁻ X in jointTightRegions.region g p n L K, topology.orbitSum o F X
      ∂jointGeometry.wpMeasure g (p + n) (Fin.append L K)) =
      ((topology.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
        ∫⁻ x : Fin 0 → ℝ in {x | ∀ i, 0 ≤ x i},
          F x * ENNReal.ofReal ((topology.cut o).tightCutKernel jointTightRegions L K x) *
          ∏ i, ENNReal.ofReal (x i) := by
  have hA (i) : 0 ≤ Fin.append L K i := by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hL i
    | right i => rw [Fin.append_right]; exact hK i
  have hn : Stable g (p + n) := by unfold Stable at *; omega
  have hV : ENNReal.ofReal (tightVolume jointTightRegions g p n L K) =
      jointGeometry.wpMeasure g (p + n) (Fin.append L K) (jointTightRegions.region g p n L K) :=
    ENNReal.ofReal_toReal (CuspDefect.full_finite hn hA _)
  have hU : {x : Fin 0 → ℝ | ∀ i, 0 ≤ x i} = univ := by ext; simp
  have hM : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1
    simp
  have hF : ∀ x : Fin 0 → ℝ, F x = F 0 := fun _ => congrArg F (Subsingleton.elim _ _)
  simp_rw [orbit o hs L K F, orientationStabilizerIndex_rank_zero, descriptor o,
    empty_kernel hs L K hL hK, hV, hU, show ∀ x : Fin 0 → ℝ,
      (∏ i, ENNReal.ofReal (x i)) = 1 from by simp]
  rw [setLIntegral_const]
  simp only [hF, setLIntegral_const, hM, mul_one, Nat.cast_one, inv_one, one_mul]

end WP.V5.GenuineChildCut.TightAssignedZero
end
