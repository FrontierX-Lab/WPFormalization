import Papers.WP.Proof.RandomGeometry.PantsOrbitLabels
import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsStarVolume
import Papers.WP.Proof.RandomGeometry.PantsStarPlanar

/-! Actual pants-star orbit facts in EVERY genus. Three residual original
cusps distinguish the root even in genus zero; no genus>=2 is smuggled into
the fixed-genus statement, and the four-punctured-sphere finite exception
is excluded by an explicit eventual cusp threshold. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.HTMoments
open WP.External WP.RandomGeometry Finset
open scoped Classical ENNReal

lemma star_stable_all_genus (g n r : ℕ) (f : PantsLabels n r) (hn : 2*r+3 ≤ n) :
    ∀ c, WP.Stable ((pantsCutGraph g n r f).genus c)
      ((pantsCutGraph g n r f).boundaryCount c) := by
  intro c
  refine Fin.cases ?_ (fun i => ?_) c
  · change 2 < 2*g + (pantsCutGraph g n r f).boundaryCount (0 : Fin (r+1))
    rw [pantsStar_root_boundaryCount g n r f (by omega)]
    omega
  · have hc := pantsStar_leaf_boundaryCount g n r f i
    change 2 < 2*(if i.succ=0 then g else 0) + _
    rw [ite_eq_right (Fin.succ_ne_zero i), hc]
    norm_num

lemma star_isomorphism_root (g n r : ℕ) (f q : PantsLabels n r)
    (hn : 2*r+3 ≤ n)
    (I : MulticurveCutData.Isomorphism (pantsCutGraph g n r f) (pantsCutGraph g n r q)) :
    I.vertexEquiv (0 : Fin (r+1)) = (0 : Fin (r+1)) := by
  classical
  have hcard : ((pantsCutGraph g n r q).cuspSet {I.vertexEquiv (0 : Fin (r+1))}).card = n-2*r := by
    have he := congrArg Finset.card (I.cuspSet_vertices {(0 : Fin (r+1))})
    have hr : ((pantsCutGraph g n r f).cuspSet {(0 : Fin (r+1))}).card = n-2*r := by
      simpa only [MulticurveCutData.cuspSet, Fintype.card_subtype, Nat.card_eq_fintype_card,
        Finset.mem_singleton]
        using pantsStar_root_cusp_card g n r f
    simpa [MulticurveCutData.Isomorphism.vertices, hr] using he
  have hcases : I.vertexEquiv (0 : Fin (r+1)) = (0 : Fin (r+1)) ∨
      ∃ i : Fin r, I.vertexEquiv (0 : Fin (r+1)) = i.succ :=
    Fin.cases (motive := fun c : Fin (r+1) => c=0 ∨ ∃ i : Fin r, c=i.succ)
      (Or.inl rfl) (fun i => Or.inr ⟨i,rfl⟩) (I.vertexEquiv (0 : Fin (r+1)))
  rcases hcases with h | ⟨i, hi⟩
  · exact h
  · rw [hi, (pantsStar_leafData g n r q i).two_cusps] at hcard
    omega

lemma star_isomorphism_labels (g n r : ℕ) (f q : PantsLabels n r)
    (hn : 2*r+3 ≤ n)
    (I : MulticurveCutData.Isomorphism (pantsCutGraph g n r f) (pantsCutGraph g n r q)) :
    f = q := by
  classical
  have hv0 := star_isomorphism_root g n r f q hn I
  have hflip : ∀ i, I.flip i = false := by
    intro i
    cases hi : I.flip i
    · rfl
    · have hh : I.vertexEquiv (0 : Fin (r+1)) = i.succ := by
        simpa [pantsCutGraph, hi] using I.edge_eq i 0
      exact (Fin.succ_ne_zero i (hv0.symm.trans hh).symm).elim
  have hleaf (i : Fin r) : I.vertexEquiv i.succ = i.succ := by
    simpa [pantsCutGraph, hflip i] using I.edge_eq i 1
  apply pantsLabels_eq_of_row_cover f q
  intro i j
  apply pantsStar_leaf_cusp_exists g n r q i (f.val (i,j))
  have hh := I.cusp_eq (f.val (i,j))
  rw [pantsCutGraph_cusp_pair] at hh
  exact hh.symm.trans (hleaf i)

lemma star_flip_eq_false (g n r : ℕ) (f : PantsLabels n r) (hn : 2*r+3 ≤ n)
    (b : Fin r → Bool) (hb : (pantsCutGraph g n r f).FlipPreserves b) :
    b = fun _ => false := by
  obtain ⟨v,hg,hc,he⟩ := hb
  let I : MulticurveCutData.Isomorphism (pantsCutGraph g n r f) (pantsCutGraph g n r f) :=
    ⟨v,b,hg,hc,he⟩
  have hv0 := star_isomorphism_root g n r f f hn I
  funext i
  have h := he i 0
  cases hi : b i
  · rfl
  · have hh : v (0 : Fin (r+1)) = i.succ := by
      simpa [pantsCutGraph, hi] using h
    have h0 : v (0 : Fin (r+1)) = (0 : Fin (r+1)) := hv0
    exact (Fin.succ_ne_zero i (h0.symm.trans hh).symm).elim

lemma star_orientation_index (g n r : ℕ) (f : PantsLabels n r) (hn : 2*r+3 ≤ n) :
    (pantsCutGraph g n r f).orientationStabilizerIndex = 1 := by
  classical
  unfold MulticurveCutData.orientationStabilizerIndex
  have hd : (pantsCutGraph g n r f).FlipPreserves (fun _ => false) := by
    refine ⟨Equiv.refl _, ?_, ?_, ?_⟩ <;> simp
  let : Unique {b : Fin r → Bool // (pantsCutGraph g n r f).FlipPreserves b} :=
    ⟨⟨fun _ => false, hd⟩, fun b => Subtype.ext (star_flip_eq_false g n r f hn b.val b.property)⟩
  exact Nat.card_unique

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

lemma star_orbit_labels_surjective (g n r : ℕ) (hn : 2*r+3 ≤ n) :
    Function.Surjective (pantsOrbitLabel T : PantsStarOrbit T g n r → PantsLabels n r) := by
  intro f
  obtain ⟨o,⟨I⟩⟩ := T.cut_realizes (pantsCutGraph g n r f)
    (star_stable_all_genus g n r f hn) (pantsStar_connected g n r f) (pantsStar_euler g n r f)
  let p : PantsStarOrbit T g n r := ⟨o,f,⟨I⟩⟩
  exact ⟨p, star_isomorphism_labels g n r _ f hn ((pantsOrbitLabelIso T p).trans I.symm)⟩

def starOrbitLabelEquiv (g n r : ℕ) (hn : 2*r+3 ≤ n) :
    PantsStarOrbit T g n r ≃ PantsLabels n r :=
  Equiv.ofBijective (pantsOrbitLabel T)
    ⟨pantsOrbitLabel_injective T, star_orbit_labels_surjective T g n r hn⟩

theorem star_orbit_card_all_genus (g n r : ℕ) (hn : 2*r+3 ≤ n) :
    Fintype.card (PantsStarOrbit T g n r) * 2^r = n.descFactorial (2*r) := by
  rw [Fintype.card_congr (starOrbitLabelEquiv T g n r hn)]
  exact pantsLabels_card n r

theorem star_orbit_coefficient_all_genus {g n r : ℕ} (hn : 2*r+3 ≤ n)
    (o : PantsStarOrbit T g n r) : T.coefficient o.val = 1 := by
  have hI := (pantsOrbitLabelIso T o).orientationStabilizerIndex_eq
  rw [star_orientation_index _ _ _ _ hn] at hI
  simp [MulticurveTopology.coefficient, ← hI]

theorem star_root_volume_all_genus (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n r : ℕ) (f : PantsLabels n r) (hn : 2*r+3 ≤ n)
    (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) :
    wpVolume G ((pantsCutGraph g n r f).genus (0 : Fin (r+1)))
      ((pantsCutGraph g n r f).boundaryCount (0 : Fin (r+1)))
      ((pantsCutGraph g n r f).boundaryLengths x (0 : Fin (r+1))) =
        WP.boundaryVolumeModel P g (n-r) (activeBoundaryLengths (show r ≤ n-r by omega) x) := by
  have hs := star_stable_all_genus g n r f hn (0 : Fin (r+1))
  change wpVolume G g _ _ = _
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G g _ _ hs
    (pantsStar_boundary_lengths_nonneg g n r f x hx (0 : Fin (r+1)))]
  have he := WP.boundaryVolumeModel_reindex P g (n-r) _
    ((pantsCutGraph g n r f).boundaryLengths x (0 : Fin (r+1)))
    (pantsStarRootLengthIndexEquiv g n r f (by omega))
  rw [pantsStar_root_lengths g n r f (by omega) x] at he
  exact he.symm

theorem star_volumeProduct_all_genus (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n r : ℕ) (f : PantsLabels n r) (hn : 2*r+3 ≤ n)
    (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (pantsCutGraph g n r f).volumeProduct G x =
      WP.boundaryVolumeModel P g (n-r) (activeBoundaryLengths (show r ≤ n-r by omega) x) := by
  change (∏ c : Fin (r+1), wpVolume G _ _ _) = _
  rw [Fin.prod_univ_succ, star_root_volume_all_genus P G g n r f hn x hx]
  have hleaf : (∏ i : Fin r, wpVolume G ((pantsCutGraph g n r f).genus i.succ)
      ((pantsCutGraph g n r f).boundaryCount i.succ)
      ((pantsCutGraph g n r f).boundaryLengths x i.succ)) = 1 := by
    exact Finset.prod_eq_one (fun i _ => pantsStar_leaf_volume P G g n r f x hx i)
  rw [hleaf, mul_one]

end WP.V5.Stage1.HTMoments
