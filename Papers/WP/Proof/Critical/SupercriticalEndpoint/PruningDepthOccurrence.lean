import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthLaw

/-! Recognition of the ordered-path class event from a realized cut. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.EndpointCuts

open WP.External WP.Critical WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedGenus
open Finset
open scoped BigOperators ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (T : MulticurveTopology.{u, v, w, z} G H) {g n s : ℕ}

/-- An actual short ordered cut with the path incidence and genus-zero
nonroot pieces belongs to the aggregated measurable event. Stability of the
actual pieces supplies all cusp allocation constraints. -/
theorem actual_qAncestry_realization_mem_event (hg : 17 ≤ g) {δ : ℝ}
    (X : G.Moduli g n (fun _ => 0))
    (o : T.Orbit g n (s + 1)) (f : Fin (s + 1) → H.Primitive g n X)
    (ho : T.orbitMem o X f) (hδ : ∀ i, H.length (f i) ≤ δ)
    (R : (qAncestrySkeleton s).Realization (T.cut o))
    (hgen : ∀ i ∈ qAncestryPlanarVertices s, R.genus i = 0) :
    X ∈ qAncestryClassEvent T g n s δ := by
  let d : Fin (s + 2) → ℕ := fun i => cutCuspHistogram R.cusps i
  let a : Fin s → ℕ := fun i => d i.castSucc.succ
  let c := d (Fin.last s).succ
  have hsum : d 0 + (∑ i, a i) + c = n := by
    have hh := cutCuspHistogram_sum R.cusps
    change (∑ i, d i) = n at hh
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hh
    change d 0 + ((∑ i, a i) + c) = n at hh
    omega
  have hK : (∑ i, a i) + c ≤ n := by omega
  have hA (i : Fin s) : 1 ≤ a i := by
    have h := R.stable (T.cut_stable o) i.castSucc.succ
    have hdeg : (qAncestrySkeleton s).degree i.castSucc.succ = 2 := by
      rw [qAncestrySkeleton_degree, ite_eq_left]
      have := i.isLt
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    rw [hgen _ (by simp [qAncestryPlanarVertices]),
      CutSkeleton.boundaryCount_cuspHistogram, hdeg] at h
    change Stable 0 (a i + 2) at h
    unfold Stable at h
    omega
  have hC : 2 ≤ c := by
    have h := R.stable (T.cut_stable o) (Fin.last s).succ
    have hdeg : (qAncestrySkeleton s).degree (Fin.last s).succ = 1 := by
      simp [qAncestrySkeleton_degree]
    rw [hgen _ (by simp [qAncestryPlanarVertices]),
      CutSkeleton.boundaryCount_cuspHistogram, hdeg] at h
    change Stable 0 (c + 1) at h
    unfold Stable at h
    omega
  have hlabel : ∀ i, d i = qAncestryCuspNumbers n s a c i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [qAncestryCuspNumbers, Fin.cons_zero]
      omega
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [qAncestryCuspNumbers, c]
      · simp [qAncestryCuspNumbers, a]
  let U := qAncestryPlanarVertices s
  have hUn : U.Nonempty := ⟨(Fin.last s).succ, by simp [U, qAncestryPlanarVertices]⟩
  have hU0 : (Finset.univ \ U) = {0} := by ext i; simp [U, qAncestryPlanarVertices]
  have hlarge :
      2 * genusDeficit (s + 1) (s + 2) U (fun _ => 0) + (Finset.univ \ U).card + 16 ≤ g := by
    simpa [genusDeficit, hU0] using hg
  let p : RootedOrbits T (qAncestrySkeleton s) U (fun _ => 0) :=
    ⟨o, R, hgen⟩
  have hp : p ∈ rootedClassSet T (qAncestrySkeleton s) U
      (fun _ => 0) (qAncestryCuspNumbers n s a c) :=
    (rootedClassSet_mem_iff_realization T (qAncestrySkeleton s) U (fun _ => 0)
      (qAncestrySkeleton_connected s) hUn hlarge _ p).mpr ⟨R, hgen, fun i _ => hlabel i⟩
  let aF : Fin s → Fin (n + 1) := fun i => ⟨a i, by
    have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega⟩
  let cF : Fin (n + 1) := ⟨c, by omega⟩
  exact actual_qAncestry_class_mem_event T aF cF hA hC hK X p hp f ho hδ

end WP.V5.EndpointCuts
