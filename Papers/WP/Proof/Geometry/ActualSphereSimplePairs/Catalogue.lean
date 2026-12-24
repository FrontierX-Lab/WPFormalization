import Papers.WP.Proof.Geometry.ActualSphereSimplePairs.Path

/-! Exact complete original sphere TWO-curve orbit catalogue. Every original
cusp label is assigned to the middle or one of the two edge-labelled ends. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators ENNReal
universe u v w z
namespace WP.V5.SphereSimple
open WP.External
variable {n : ℕ}

def PathLabels (n : ℕ) :=
  {q : Fin n → Fin 3 // ∀ c, WP.Stable 0 ((pathCut q).boundaryCount c)}

instance : Fintype (PathLabels n) := by
  unfold PathLabels
  infer_instance

theorem path_orientation_index (q : Fin n → Fin 3) :
    (pathCut q).orientationStabilizerIndex = 1 := by
  unfold MulticurveCutData.orientationStabilizerIndex
  have hf : (pathCut q).FlipPreserves (fun _ => false) := by
    exact ⟨Equiv.refl _,(fun _ => rfl),(fun _ => rfl),by intros; simp⟩
  have hb (b : Fin 2 → Bool) (h : (pathCut q).FlipPreserves b) : b=fun _ => false := by
    obtain ⟨v,_,_,he⟩ := h
    exact path_flip_false v b he
  let _ : Unique {b : Fin 2 → Bool // (pathCut q).FlipPreserves b} :=
    ⟨⟨fun _ => false,hf⟩,fun b => Subtype.ext (hb b.val b.property)⟩
  exact Nat.card_unique

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H)

def orbitPathLabels (o : T.Orbit 0 n 2) : PathLabels n :=
  ⟨pathLabels (T.cut o) (T.cut_connected o) (T.cut_euler o),
    (sphere_path_isomorphism (T.cut o) (T.cut_connected o) (T.cut_euler o)).stable
      (T.cut_stable o)⟩

theorem orbitPathLabels_injective : Function.Injective (orbitPathLabels T (n:=n)) := by
  intro o p hop
  have hq : pathLabels (T.cut o) (T.cut_connected o) (T.cut_euler o) =
      pathLabels (T.cut p) (T.cut_connected p) (T.cut_euler p) := congrArg Subtype.val hop
  let Io := sphere_path_isomorphism (T.cut o) (T.cut_connected o) (T.cut_euler o)
  have Ip : (T.cut p).Isomorphism
      (pathCut (pathLabels (T.cut o) (T.cut_connected o) (T.cut_euler o))) := by
    rw [hq]
    exact sphere_path_isomorphism (T.cut p) (T.cut_connected p) (T.cut_euler p)
  exact T.cut_classifies o p ⟨Io.trans Ip.symm⟩

theorem orbitPathLabels_surjective : Function.Surjective (orbitPathLabels T (n:=n)) := by
  intro q
  obtain ⟨o,⟨I⟩⟩ := T.cut_realizes (g:=0) (pathCut q.val) q.property
    (pathCut_connected q.val) (pathCut_euler q.val)
  refine ⟨o,Subtype.ext ?_⟩
  let J := sphere_path_isomorphism (T.cut o) (T.cut_connected o) (T.cut_euler o)
  exact (path_isomorphism_cusps q.val (orbitPathLabels T o).val (I.trans J)).symm

def sphereTwoEdgeEquiv : T.Orbit 0 n 2 ≃ PathLabels n :=
  Equiv.ofBijective (orbitPathLabels T) ⟨orbitPathLabels_injective T,orbitPathLabels_surjective T⟩

theorem sphere_two_edge_coefficient (o : T.Orbit 0 n 2) : T.coefficient o=1 := by
  unfold MulticurveTopology.coefficient
  rw [(sphere_path_isomorphism (T.cut o) (T.cut_connected o) (T.cut_euler o)).orientationStabilizerIndex_eq,
    path_orientation_index]
  simp

theorem actual_sphere_two_edge_kernel_sum (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ o : T.Orbit 0 n 2, (T.coefficient o).toReal*(T.cut o).volumeProduct G x) =
      ∑ q : PathLabels n, (pathCut q.val).volumeProduct G x := by
  calc
    _ = ∑ o : T.Orbit 0 n 2, (pathCut (sphereTwoEdgeEquiv T o).val).volumeProduct G x := by
      apply Finset.sum_congr rfl
      intro o _
      rw [sphere_two_edge_coefficient,ENNReal.toReal_one,one_mul]
      exact (sphere_path_isomorphism (T.cut o) (T.cut_connected o) (T.cut_euler o)).volumeProduct_eq
        G x hx (T.cut_stable o)
    _ = _ := Equiv.sum_comp (sphereTwoEdgeEquiv T)
      (fun q : PathLabels n => (pathCut q.val).volumeProduct G x)

end WP.V5.SphereSimple
