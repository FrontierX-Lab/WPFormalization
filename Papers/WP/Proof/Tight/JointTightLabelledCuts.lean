import Papers.WP.Proof.Tight.JointTightActual
import Papers.WP.Proof.Tight.JointStableCutEnvelope

/-! Tight child masses indexed by ordinary labelled cut orbits.
All external cusp labels are retained, including for isomorphic children.
Orientations of cut edges can be reversed without altering any length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightLabelledCuts

open Set Function Finset MeasureTheory External TightMoments TightMoments.StringFlow
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open WP.Critical WP.Critical.CutGraphOrbits TightSeparating TightSeparating.RawCuts

variable {g p n m k Q : ℕ}

theorem geometric (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (k : ℕ) :
    tightVolume jointTightRegions g p k L (fun _ => 0) = physical jointTheory g k L := by
  rw [physical_coefficient]
  have h := TightActual.coefficient g p hs L hL k
  rw [← h]
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem reindex (hs : Stable g m) (L : Fin m → ℝ) (hL : ∀ i, 0 ≤ L i) (k : ℕ)
    (e : Fin p ≃ Fin m) :
    tightVolume jointTightRegions g p k (L ∘ e) (fun _ => 0) =
      tightVolume jointTightRegions g m k L (fun _ => 0) := by
  have he : p = m := by simpa using Fintype.card_congr e
  rw [geometric (show Stable g p by rwa [he]) (L ∘ e) (fun i => hL (e i)),
    geometric hs L hL, CuspDefect.physical_equiv]

def lengths (D : MulticurveCutData n k) (x : Fin k → ℝ) (c : Fin D.components) :
    Fin (CutGraphData.degree D c) → ℝ := fun i =>
  x (((Fintype.equivFin {e : Fin k × Fin 2 // D.edgeVertex e = c}).symm i).val.1)

def childMass (D : MulticurveCutData n k) (x : Fin k → ℝ) : ℝ :=
  ∏ c, tightVolume jointTightRegions (D.genus c) (CutGraphData.degree D c)
    (CutGraphData.cuspCount D c) (lengths D x c) (fun _ => 0)

def weightAt (S : CutSkeleton k Q) (x : Fin k → ℝ)
    (b : (Fin Q → ℕ) × (Fin n → Fin Q)) : ℝ :=
  ∏ i, tightVolume jointTightRegions (b.1 i) (S.degree i)
    (cutCuspHistogram b.2 i) (lengths S.emptyCuspData x i) (fun _ => 0)

variable {D : MulticurveCutData n k} {S : CutSkeleton k Q}

theorem transport (R : S.Realization D) (x : Fin k → ℝ) (c : Fin D.components) :
    ∃ e : Fin (CutGraphData.degree D c) ≃ Fin (S.degree (R.vertices c)),
      lengths D x c = lengths S.emptyCuspData x (R.vertices c) ∘ e := by
  let e : {j : Fin k × Fin 2 // D.edgeVertex j = c} ≃
      {j : Fin k × Fin 2 // S.edgeVertex j = R.vertices c} :=
    R.isomorphism.halfEdgeEquiv.subtypeEquiv (by
      intro j
      change D.edgeVertex j = c ↔
        (S.cutData R.genus R.cusps).edgeVertex (R.isomorphism.halfEdgeEquiv j) =
          R.isomorphism.vertexEquiv c
      rw [R.isomorphism.halfEdgeEquiv_incidence]
      exact R.isomorphism.vertexEquiv.injective.eq_iff.symm)
  let u := Fintype.equivFin {j : Fin k × Fin 2 // D.edgeVertex j = c}
  let v := Fintype.equivFin {j : Fin k × Fin 2 // S.edgeVertex j = R.vertices c}
  refine ⟨(u.symm.trans e).trans v, ?_⟩
  funext i
  change x (u.symm i).val.1 = x (v.symm (v (e (u.symm i)))).val.1
  rw [v.symm_apply_apply]
  rfl

theorem mass_transport (R : S.Realization D) (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∀ c, Stable (D.genus c) (CutGraphData.degree D c)) :
    childMass D x = weightAt S x (R.genus, R.cusps) := by
  unfold childMass weightAt
  rw [← Equiv.prod_comp R.vertices (fun i => tightVolume jointTightRegions
    (R.genus i) (S.degree i) (cutCuspHistogram R.cusps i)
    (lengths S.emptyCuspData x i) (fun _ => 0))]
  apply prod_congr rfl
  intro i _
  obtain ⟨e, he⟩ := transport R x i
  rw [he, R.cuspCount_eq, CutSkeleton.Realization.genus, R.vertices.symm_apply_apply]
  exact reindex (by rw [← R.degree_eq]; exact hs i) _ (fun _ => hx _) _ e

universe w z

variable {H : HyperbolicCurveGeometry.{0, 0, w} jointGeometry}
    (A : MulticurveTopology.{0, 0, w, z} jointGeometry H) (S : CutSkeleton k Q)

theorem sum_le (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i)
    (s : Finset (Orbits A S (g := g) (n := n)))
    (hs : ∀ o ∈ s, Eligible A o.val) :
    (∑ o ∈ s, childMass (A.cut o.val) x) ≤
      ∑ a ∈ genera A S s, ∑ b : Fin n → Fin Q, weightAt S x (a, b) := by
  classical
  rw [← sum_product _ _ (weightAt S x)]
  apply sum_le_sum_of_injOn (allocation A S) (allocation_injective A S).injOn
  · intro q hq
    obtain ⟨o, ho, rfl⟩ := mem_image.mp hq
    exact mem_product.mpr ⟨mem_image_of_mem _ ho, mem_univ _⟩
  · intro o ho
    exact (mass_transport (realization A S o) x hx (hs o ho).2).le
  · intro q _ _
    unfold weightAt
    apply prod_nonneg
    exact fun _ _ => ENNReal.toReal_nonneg

theorem labelled (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i)
    (a : Fin Q → ℕ) (hp : ∀ i, 1 ≤ S.degree i)
    (hs : ∀ i, Stable (a i) (S.degree i)) (n : ℕ) :
    (∑ b : Fin n → Fin Q, weightAt S x (a, b)) =
      (2 * Real.pi ^ 2) ^ ((∑ i, dimension (a i) (S.degree i)) + n) *
        (n.factorial : ℝ) *
        realCoeff (cutProductG jointTheory a S.degree (lengths S.emptyCuspData x)) n :=
  TightActual.cut_labeled_coefficient a S.degree hp hs (lengths S.emptyCuspData x)
    (fun _ _ => hx _) n

end WP.V5.GenuineChildCut.TightLabelledCuts
end
