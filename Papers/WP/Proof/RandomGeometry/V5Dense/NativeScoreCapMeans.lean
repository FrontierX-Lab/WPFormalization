import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCapCardinality
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreCount

/-! The native one-waist count for the original fixed-score and
compact-mark window. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped BigOperators Classical ENNReal UpperHalfPlane MatrixGroups
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.RandomGeometry WP.Critical WP.V5.EndpointWaists

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

/-- The original finite cap catalogue with the literal score radius of
its own cusp-size band on each candidate. -/
abbrev NativeScoreCapCandidatesAtLift (X : G.Moduli g n (fun _ => 0)) (t : ℝ) (marks : Set ℝ)
    (lift : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass lift.group) :=
  Σ j : ↥(capScoreMarkIndices g n marks),
    NativePlanarStarCandidatesAtLift A hc T (capScoreRadius P g n (j.val + 2) t) X
      (fun _ : Fin 1 => j.val + 2) lift labels

abbrev NativeScoreCapCandidates (X : G.Moduli g n (fun _=>0)) (t : ℝ) (marks : Set ℝ) :=
  NativeScoreCapCandidatesAtLift A hc T X t marks (chosenSourceLift (A.model g n X).surface) (β X)

/-- The varying score radius is only a bound on the original physical
waist. It does not change the literal singleton descriptor. -/
theorem native_single_waist_descriptor_eq {W V : ℝ}
    (X : G.Moduli g n (fun _=>0))
    (σ : Window (A.model g n X) 1 W) (τ : Window (A.model g n X) 1 V)
    (h : σ.val 0 = τ.val 0) :
    descriptor (A.model g n X) (hc g n X) (chosenSourceLift (A.model g n X).surface) (β X) σ =
      descriptor (A.model g n X) (hc g n X) (chosenSourceLift (A.model g n X).surface) (β X) τ := by
  have hMaps : σ.val = τ.val := funext (fun i => Fin.eq_zero i ▸ h)
  rcases σ with ⟨σ,hσ⟩
  rcases τ with ⟨τ,hτ⟩
  dsimp only at hMaps
  subst τ
  rfl

/-- The native score catalogue counts each original physical waist once,
including across different cap sizes with different cutoff radii. -/
theorem native_score_cap_waist_injective (hg : 1 ≤ g) (X : G.Moduli g n (fun _=>0))
    (t : ℝ) (marks : Set ℝ) :
    Function.Injective (fun s : NativeScoreCapCandidates A hc T β X t marks => s.2.2.val.val 0) := by
  rintro ⟨j,o,⟨σ,hσ⟩⟩ ⟨k,p,⟨τ,hτ⟩⟩ h
  have hDesc := native_single_waist_descriptor_eq A hc β X σ τ h
  have hτ' : Nonempty ((descriptor (A.model g n X) (hc g n X)
      (chosenSourceLift (A.model g n X).surface) (β X) σ).Isomorphism (T.cut p.val)) :=
    hDesc.symm ▸ hτ
  let I := hσ.some.symm.trans hτ'.some
  let a := originalCapOrbitChild T o
  let b := originalCapOrbitChild T p
  have hb : I.vertexEquiv a = b := original_cap_orbit_child_unique T hg p _
    ((I.genus_eq a).trans (original_cap_orbit_child_genus T o))
  have hNum := I.boundaryCount_eq a
  rw [hb,original_cap_orbit_child_boundary_count T o,original_cap_orbit_child_boundary_count T p] at hNum
  have hj : j = k := by apply Subtype.ext; omega
  subst k
  have hTuple : σ = τ := Subtype.ext (funext (fun i => Fin.eq_zero i ▸ h))
  subst τ
  have ho : o = p := Subtype.ext (T.cut_classifies o.val p.val ⟨I⟩)
  subst p
  rfl

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T)

include Slices MI in
/-- The true native finite catalogue has the original first moment
with the individual physical waist radius at each mark, including
its measurability on the actual WP sample. -/
theorem native_score_cap_count_mean_eq
    (hg : WP.Stable g n) (hg₁ : 1 ≤ g) (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (t : ℝ) (marks : Set ℝ) :
    let Z := fun X => (Fintype.card (NativeScoreCapCandidates A hc T β X t marks):ℝ≥0∞)
    Measurable Z ∧ (∫⁻ X, Z X ∂wpProbability G g n) =
      ∫⁻ X, (capScoreCount H X t marks:ℝ≥0∞) ∂wpProbability G g n := by
  intro Z
  let J := ↥(capScoreMarkIndices g n marks)
  let L (j : J) := capScoreRadius P g n (j.val+2) t
  let f (j : J) := nativePlanarStarWindowCount A hc T β (fun _ : Fin 1 => j.val+2) (L j)
  have hZ : Z = fun X => ∑ j : J, f j X := by
    funext X
    dsimp only [Z,NativeScoreCapCandidates]
    rw [Fintype.card_sigma,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => (
      native_planar_star_window_count_eq_card A hc T β (L j) X (fun _ : Fin 1 => j.val+2)).symm)
  have hLaw (j : J) := native_one_waist_window_count_law A hc T β W₀ Slices MI hg hg₁
    hLabels h11 h20 (j.val+2) (L j)
  rw [hZ]
  refine ⟨Finset.measurable_sum _ (fun j _ => (hLaw j).1),?_⟩
  rw [lintegral_finsetSum _ (fun j _ => (hLaw j).1)]
  simp_rw [(hLaw _).2]
  rw [Finset.sum_coe_sort (capScoreMarkIndices g n marks) (fun j =>
    ∫⁻ X : G.Moduli g n (fun _=>0), (H.planarCount X (j+2) (capScoreRadius P g n (j+2) t):ℝ≥0∞) ∂wpProbability G g n)]
  simp only [capScoreCount,Nat.cast_sum]
  exact (lintegral_finsetSum _ (fun j _ =>
    (measurable_of_countable (fun a : ℕ => (a:ℝ≥0∞))).comp
      (H.measurable_planarCount g n (j+2) (capScoreRadius P g n (j+2) t)))).symm

end WP.V5.DenseCapCount
