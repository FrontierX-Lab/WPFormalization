import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarIntegration
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarVolume

/-! The genuine one-edge planar cut for every positive root genus.
The orbifold component-volume convention is retained: no extra handle half. -/
noncomputable section
universe u v w z
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseTorus
open WP.External WP.RandomGeometry

lemma positive_genus_one_edge_stable (g n k : ℕ)
    (f : PlanarLabelBlocks n 1 (fun _ => k)) (hg : 1 ≤ g) (hk : 2 ≤ k) :
    ∀ c, Stable ((generalPlanarStarCut g n 1 (fun _ => k) f).genus c)
      ((generalPlanarStarCut g n 1 (fun _ => k) f).boundaryCount c) := by
  intro c
  refine Fin.cases ?_ (fun i => ?_) c
  · rw [show (generalPlanarStarCut g n 1 (fun _ => k) f).genus (0 : Fin 2) = g by
      simp [generalPlanarStarCut]]
    rw [generalPlanarStarCut_root_boundaryCount]
    simp only [Fin.sum_univ_one]
    unfold Stable
    omega
  · rw [show (generalPlanarStarCut g n 1 (fun _ => k) f).genus i.succ = 0 by
      simp [generalPlanarStarCut]]
    rw [generalPlanarStarCut_leaf_boundaryCount]
    unfold Stable
    omega

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)

lemma positive_genus_one_edge_label_surjective {g n k : ℕ}
    (hg : 1 ≤ g) (hk : 2 ≤ k) :
    Function.Surjective
      (generalPlanarOrbitLabel T : GeneralPlanarStarOrbit T g n 1 (fun _ => k) →
        PlanarLabelBlocks n 1 (fun _ => k)) := by
  intro f
  obtain ⟨o, ⟨I⟩⟩ := T.cut_realizes (generalPlanarStarCut g n 1 (fun _ => k) f)
    (positive_genus_one_edge_stable g n k f hg hk)
    (generalPlanarStarCut_connected g n 1 (fun _ => k) f)
    (generalPlanarStarCut_euler g n 1 (fun _ => k) f)
  let q : GeneralPlanarStarOrbit T g n 1 (fun _ => k) := ⟨o, f, ⟨I⟩⟩
  exact ⟨q, generalPlanarOrbit_labels_unique T (by omega) o _ f
    (generalPlanarOrbitLabelIso T q) I⟩

def positiveGenusOneEdgeLabelEquiv {g n k : ℕ} (hg : 1 ≤ g) (hk : 2 ≤ k) :
    GeneralPlanarStarOrbit T g n 1 (fun _ => k) ≃ PlanarLabelBlocks n 1 (fun _ => k) :=
  Equiv.ofBijective (generalPlanarOrbitLabel T)
    ⟨generalPlanarOrbitLabel_injective T, positive_genus_one_edge_label_surjective T hg hk⟩

lemma positive_genus_one_edge_card_real (g n k : ℕ) (hg : 1 ≤ g) (hk : 2 ≤ k) :
    (Fintype.card (GeneralPlanarStarOrbit T g n 1 (fun _ => k)) : ℝ) =
      (n.descFactorial k : ℝ) / (k.factorial : ℝ) := by
  have hc : Fintype.card (GeneralPlanarStarOrbit T g n 1 (fun _ => k)) * k.factorial =
      n.descFactorial k := by
    rw [Fintype.card_congr (positiveGenusOneEdgeLabelEquiv T hg hk)]
    simpa only [Fin.sum_univ_one, Fin.prod_univ_one] using
      planarLabelBlocks_card n 1 (fun _ => k)
  apply (eq_div_iff (by exact_mod_cast (Nat.factorial_ne_zero k))).mpr
  exact_mod_cast hc

/-- The same actual MI coefficient, including k=n at genus one, is one.
The intact torus's orbifold half already belongs to its component volume. -/
lemma positive_genus_one_edge_coefficient {g n k : ℕ} (hg : 1 ≤ g)
    (o : GeneralPlanarStarOrbit T g n 1 (fun _ => k)) : T.coefficient o.val = 1 := by
  have hI := (generalPlanarOrbitLabelIso T o).orientationStabilizerIndex_eq
  rw [generalPlanarStarCut_orientation_index _ _ _ _ _ (by omega)] at hI
  simp [MulticurveTopology.coefficient, ←hI]

lemma positive_genus_one_edge_root_volume (g n k : ℕ)
    (f : PlanarLabelBlocks n 1 (fun _ => k)) (hg : 1 ≤ g)
    (x : Fin 1 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    wpVolume G ((generalPlanarStarCut g n 1 (fun _ => k) f).genus (0 : Fin 2))
      ((generalPlanarStarCut g n 1 (fun _ => k) f).boundaryCount (0 : Fin 2))
      ((generalPlanarStarCut g n 1 (fun _ => k) f).boundaryLengths x (0 : Fin 2)) =
      boundaryVolumeModel P g (n - (∑ _ : Fin 1, k) + 1)
        (generalPlanarStarRootLengths n 1 (fun _ => k) x) := by
  have hs : Stable g ((generalPlanarStarCut g n 1 (fun _ => k) f).boundaryCount (0 : Fin 2)) := by
    rw [generalPlanarStarCut_root_boundaryCount]
    simp only [Fin.sum_univ_one]
    unfold Stable
    omega
  change wpVolume G g _ _ = _
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G g _ _ hs
    (generalPlanarStar_boundary_lengths_nonneg g n 1 (fun _ => k) f x hx 0)]
  have he := boundaryVolumeModel_reindex P g (n - (∑ _ : Fin 1, k) + 1) _
    ((generalPlanarStarCut g n 1 (fun _ => k) f).boundaryLengths x (0 : Fin 2))
    (generalPlanarStarRootLengthIndexEquiv g n 1 (fun _ => k) f)
  rw [generalPlanarStar_root_lengths g n 1 (fun _ => k) f x] at he
  exact he.symm

lemma positive_genus_one_edge_volume_product {g n k : ℕ}
    (hg : 1 ≤ g) (hk : 2 ≤ k) (o : GeneralPlanarStarOrbit T g n 1 (fun _ => k))
    (x : Fin 1 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (T.cut o.val).volumeProduct G x =
      generalPlanarStarVolumeIntegrand P g n 1 (fun _ => k) x := by
  rw [←(generalPlanarOrbitLabelIso T o).volumeProduct_eq G x hx
    (positive_genus_one_edge_stable g n k _ hg hk)]
  change (∏ c : Fin (1 + 1), wpVolume G _ _ _) = _
  rw [Fin.prod_univ_succ, positive_genus_one_edge_root_volume g n k _ hg x hx]
  unfold generalPlanarStarVolumeIntegrand
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact generalPlanarStar_leaf_volume P G g n 1 (fun _ => k) _ (fun _ => hk) x hx i

end WP.V5.Stage1.RegularizedHeat.CuspDenseTorus
