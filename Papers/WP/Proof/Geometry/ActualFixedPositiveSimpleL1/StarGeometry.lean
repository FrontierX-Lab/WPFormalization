import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarWindowMoments

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators ENNReal
universe u v w z
namespace WP.V5.PositiveFixedSimple
open WP.External WP.RandomGeometry MeasureTheory

/-- A positive-genus root with an unused original cusp is genuinely stable;
this includes genus one and every number of ordered physical edges. -/
theorem star_stable (g n r : ℕ) (k : Fin r → ℕ)
    (f : PlanarLabelBlocks n r k) (hg : 1 ≤ g) (hn : (∑i,k i)<n)
    (hk : ∀i,2≤k i) :
    ∀c, WP.Stable ((generalPlanarStarCut g n r k f).genus c)
      ((generalPlanarStarCut g n r k f).boundaryCount c) := by
  intro c
  refine Fin.cases ?_ (fun i => ?_) c
  · have hc := generalPlanarStarCut_root_boundaryCount g n r k f
    change 2<2*g+_
    rw [hc]
    omega
  · have hc := generalPlanarStarCut_leaf_boundaryCount g n r k f i
    change 2<2*(if i.succ=0 then g else 0)+_
    rw [ite_eq_right (Fin.succ_ne_zero i),hc]
    have hi := hk i
    omega

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r : ℕ} {k : Fin r → ℕ}

theorem star_label_surjective (hg : 1≤g) (hn : (∑i,k i)<n) (hk : ∀i,2≤k i) :
    Function.Surjective
      (generalPlanarOrbitLabel T : GeneralPlanarStarOrbit T g n r k → PlanarLabelBlocks n r k) := by
  intro f
  obtain ⟨o,⟨I⟩⟩ := T.cut_realizes (generalPlanarStarCut g n r k f)
    (star_stable g n r k f hg hn hk) (generalPlanarStarCut_connected g n r k f)
    (generalPlanarStarCut_euler g n r k f)
  let p : GeneralPlanarStarOrbit T g n r k := ⟨o,f,⟨I⟩⟩
  exact ⟨p,generalPlanarOrbit_labels_unique T (by omega) o _ f
    (generalPlanarOrbitLabelIso T p) I⟩

def starLabelEquiv (hg : 1≤g) (hn : (∑i,k i)<n) (hk : ∀i,2≤k i) :
    GeneralPlanarStarOrbit T g n r k ≃ PlanarLabelBlocks n r k :=
  Equiv.ofBijective (generalPlanarOrbitLabel T)
    ⟨generalPlanarOrbitLabel_injective T,star_label_surjective T hg hn hk⟩

theorem star_card (hg : 1≤g) (hn : (∑i,k i)<n) (hk : ∀i,2≤k i) :
    Fintype.card (GeneralPlanarStarOrbit T g n r k)*(∏i,(k i).factorial)=
      n.descFactorial (∑i,k i) := by
  rw [Fintype.card_congr (starLabelEquiv T hg hn hk)]
  exact planarLabelBlocks_card n r k

theorem star_card_real (hg : 1≤g) (hn : (∑i,k i)<n) (hk : ∀i,2≤k i) :
    (Fintype.card (GeneralPlanarStarOrbit T g n r k) : ℝ)=
      (n.descFactorial (∑i,k i) : ℝ)/(∏i,((k i).factorial : ℝ)) := by
  have hp : (0:ℝ)<∏i,((k i).factorial : ℝ) :=
    Finset.prod_pos (fun i _ => by exact_mod_cast Nat.factorial_pos (k i))
  apply (eq_div_iff hp.ne').mpr
  exact_mod_cast star_card T hg hn hk

theorem star_coefficient (hg : 1≤g) (o : GeneralPlanarStarOrbit T g n r k) :
    T.coefficient o.val=1 := by
  have hI := (generalPlanarOrbitLabelIso T o).orientationStabilizerIndex_eq
  rw [generalPlanarStarCut_orientation_index _ _ _ _ _ (by omega)] at hI
  simp [MulticurveTopology.coefficient,←hI]

theorem star_root_volume (g n r : ℕ) (k : Fin r → ℕ) (f : PlanarLabelBlocks n r k)
    (hg : 1≤g) (hn : (∑i,k i)<n) (x : Fin r→ℝ) (hx : ∀i,0≤x i) :
    wpVolume G ((generalPlanarStarCut g n r k f).genus (0 : Fin (r+1)))
      ((generalPlanarStarCut g n r k f).boundaryCount (0 : Fin (r+1)))
      ((generalPlanarStarCut g n r k f).boundaryLengths x (0 : Fin (r+1))) =
      boundaryVolumeModel P g (n-(∑i,k i)+r) (generalPlanarStarRootLengths n r k x) := by
  have hs : WP.Stable g ((generalPlanarStarCut g n r k f).boundaryCount (0 : Fin (r+1))) := by
    rw [generalPlanarStarCut_root_boundaryCount]
    unfold WP.Stable
    omega
  change wpVolume G g _ _ = _
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G g _ _ hs
    (generalPlanarStar_boundary_lengths_nonneg g n r k f x hx (0 : Fin (r+1)))]
  have he := boundaryVolumeModel_reindex P g (n-(∑i,k i)+r) _
    ((generalPlanarStarCut g n r k f).boundaryLengths x (0 : Fin (r+1)))
    (generalPlanarStarRootLengthIndexEquiv g n r k f)
  rw [generalPlanarStar_root_lengths g n r k f x] at he
  exact he.symm

theorem star_volume_product (hg : 1≤g) (hn : (∑i,k i)<n) (hk : ∀i,2≤k i)
    (f : PlanarLabelBlocks n r k) (x : Fin r→ℝ) (hx : ∀i,0≤x i) :
    (generalPlanarStarCut g n r k f).volumeProduct G x =
      generalPlanarStarVolumeIntegrand P g n r k x := by
  change (∏c : Fin (r+1),wpVolume G _ _ _) = _
  rw [Fin.prod_univ_succ,star_root_volume g n r k f hg hn x hx]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => generalPlanarStar_leaf_volume P G g n r k f hk x hx i)

include G in
theorem star_integrand_nonnegative (hg : 1≤g) (hn : (∑i,k i)<n) (hk : ∀i,2≤k i)
    (x : Fin r→ℝ) (hx : ∀i,0≤x i) :
    0≤generalPlanarStarVolumeIntegrand P g n r k x := by
  unfold generalPlanarStarVolumeIntegrand
  apply mul_nonneg
  · rw [←WP.Geometry.wpVolume_eq_boundaryVolumeModel P G g _ _ (by unfold WP.Stable;omega)
      (generalPlanarStarRootLengths_nonneg n r k x hx)]
    exact ENNReal.toReal_nonneg
  · apply Finset.prod_nonneg
    intro i _
    have hi := hk i
    rw [←WP.Geometry.wpVolume_eq_boundaryVolumeModel P G 0 (k i+1) _ (by unfold WP.Stable;omega)
      (generalPlanarStarLeafLengths_nonneg (k i) (x i) (hx i))]
    exact ENNReal.toReal_nonneg

end WP.V5.PositiveFixedSimple
