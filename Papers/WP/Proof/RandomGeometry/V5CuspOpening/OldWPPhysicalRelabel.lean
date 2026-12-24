import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPLeafFrame

/-! Relabeling a physical WP cusp transports the original closed-tail
cutoff, including when the primitive deck generator was reversed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Set MeasureTheory
open scoped Classical ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.External WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative

universe u v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {SB : SourceBundle A hc}

/-- Ordinary cusp relabeling of the actual genus-zero WP moduli. The
relabeling preserves the original WP measure. For each original label,
the same unmarked quotient is identified by a frame which also carries
that physical cusp. Cusp generators may be chosen in either direction. -/
def ClassicalWPPhysicalCuspRelabeling (W : ClassicalWPSource SB) : Prop :=
  ∀ (n : ℕ) (hs : WP.Stable 0 n) (σ : Equiv.Perm (Fin n)),
    ∃ e : G.Moduli 0 n (fun _ => 0) ≃ᵐ G.Moduli 0 n (fun _ => 0),
      MeasurePreserving e (G.wpMeasure 0 n (fun _ => 0)) (G.wpMeasure 0 n (fun _ => 0)) ∧
      ∀ (X : G.Moduli 0 n (fun _ => 0)) (j : Fin n),
        let C := (W.typeData 0 n hs).sourceCusps X
        let D := (W.typeData 0 n hs).sourceCusps (e X)
        ∃ a : PSL2,
          (Deck (SB.group 0 n hs X)).map (MulAut.conj a).toMonoidHom =
            Deck (SB.group 0 n hs (e X)) ∧
          (a * (C.peripheral.generator j : PSL2) * a⁻¹ = (D.peripheral.generator (σ j) : PSL2) ∨
           a * (C.peripheral.generator j : PSL2) * a⁻¹ = (D.peripheral.generator (σ j) : PSL2)⁻¹)

private theorem original_cusp_cutoff_inverse_iff (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (M : NNReal) (a E : ℝ≥0∞) :
    HasOriginalCuspCutoff Γ γ⁻¹ M a E ↔ HasOriginalCuspCutoff Γ γ M a E := by
  have hRegion : cuspRegion Γ normInnerCut γ⁻¹ = cuspRegion Γ normInnerCut γ := by
    unfold cuspRegion
    congr 1
    ext x
    change dist x ((↑(γ⁻¹) : SL(2,ℝ)) • x) < _ ↔ dist x ((γ : SL(2,ℝ)) • x) < _
    rw [Subgroup.coe_inv]
    have hDist : dist x ((γ : SL(2,ℝ))⁻¹ • x) = dist x ((γ : SL(2,ℝ)) • x) := by
      calc
        _ = dist ((γ : SL(2,ℝ)) • x) ((γ : SL(2,ℝ)) • ((γ : SL(2,ℝ))⁻¹ • x)) :=
          ((isometry_smul ℍ (γ : SL(2,ℝ))).dist_eq _ _).symm
        _ = _ := by rw [smul_inv_smul,dist_comm]
    rw [hDist]
  rw [HasOriginalCuspCutoff,HasOriginalCuspCutoff,hRegion]

variable (W : ClassicalWPSource SB)

/-- Physical relabeling preserves the intrinsic cutoff event on the same
original WP source, including either direction of its cusp generator. -/
theorem original_wp_cusp_cutoff_relabel_iff (hRelabel : ClassicalWPPhysicalCuspRelabeling W)
    (n : ℕ) (hs : WP.Stable 0 n) (σ : Equiv.Perm (Fin n)) (M : NNReal) (a E : ℝ≥0∞) :
    let μ := wpProbability G 0 n
    ∃ e : G.Moduli 0 n (fun _ => 0) ≃ᵐ G.Moduli 0 n (fun _ => 0),
      MeasurePreserving e μ μ ∧
      ∀ (X : G.Moduli 0 n (fun _ => 0)) (j : Fin n),
        let C := (W.typeData 0 n hs).sourceCusps X
        let D := (W.typeData 0 n hs).sourceCusps (e X)
        let _ := C.discrete
        let _ := C.free
        let _ := D.discrete
        let _ := D.free
        HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M a E ↔
          HasOriginalCuspCutoff D.lift.group (D.atlas.generator (D.labels (σ j))) M a E := by
  intro μ
  obtain ⟨e,hMP,hGeo⟩ := hRelabel n hs σ
  refine ⟨e,⟨e.measurable,?_⟩,?_⟩
  · change (wpProbability G 0 n).map e = wpProbability G 0 n
    unfold wpProbability
    rw [Measure.map_smul _ e.measurable.aemeasurable,hMP.map_eq]
  · intro X j C D hC hF hD hFD
    let Γ := SB.group 0 n hs X
    let Λ := SB.group 0 n hs (e X)
    let γ := C.atlas.generator (C.labels j)
    let δ := D.atlas.generator (D.labels (σ j))
    obtain ⟨q,hGroup,hMatch⟩ := hGeo X j
    have hγ : (QuotientGroup.mk (γ : SL(2,ℝ)) : PSL2) = (C.peripheral.generator j : PSL2) :=
      (C.lift.projects γ).trans (C.generator_eq j).symm
    have hδ : (QuotientGroup.mk (δ : SL(2,ℝ)) : PSL2) = (D.peripheral.generator (σ j) : PSL2) :=
      (D.lift.projects δ).trans (D.generator_eq (σ j)).symm
    change HasOriginalCuspCutoff C.lift.group γ M a E ↔ HasOriginalCuspCutoff D.lift.group δ M a E
    rcases hMatch with h|h
    · have hPeriod : q * (QuotientGroup.mk (γ : SL(2,ℝ)) : PSL2) * q⁻¹ =
          (QuotientGroup.mk (δ : SL(2,ℝ)) : PSL2) := by
        rw [hγ,hδ]
        exact h
      exact original_cusp_cutoff_conjugate_lifts_iff Γ Λ C.lift D.lift
        q hGroup γ δ hPeriod M a E
    · have hPeriod : q * (QuotientGroup.mk (γ : SL(2,ℝ)) : PSL2) * q⁻¹ =
          (QuotientGroup.mk (↑(δ⁻¹) : SL(2,ℝ)) : PSL2) := by
        rw [hγ,Subgroup.coe_inv,QuotientGroup.mk_inv,hδ]
        exact h
      exact (original_cusp_cutoff_conjugate_lifts_iff Γ Λ C.lift D.lift
        q hGroup γ δ⁻¹ hPeriod M a E).trans (original_cusp_cutoff_inverse_iff D.lift.group δ M a E)

/-- A Borel screen for one physical label gives a Borel screen of the
same WP probability for any chosen label under ordinary marked
relabeling. The cutoff on the original surface has exactly the same
length, energy and support parameters. -/
theorem original_wp_borel_cutoff_relabel (hRelabel : ClassicalWPPhysicalCuspRelabeling W)
    (n : ℕ) (hs : WP.Stable 0 n) (i k : Fin n) (M : NNReal) (a E : ℝ≥0∞)
    (B : Set (G.Moduli 0 n (fun _ => 0))) (hB : MeasurableSet B)
    (hCut : ∀ X ∉ B,
      let C := (W.typeData 0 n hs).sourceCusps X
      letI := C.discrete
      letI := C.free
      HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels k)) M a E) :
    ∃ B' : Set (G.Moduli 0 n (fun _ => 0)), MeasurableSet B' ∧
      wpProbability G 0 n B' = wpProbability G 0 n B ∧
      ∀ X ∉ B',
        let C := (W.typeData 0 n hs).sourceCusps X
        letI := C.discrete
        letI := C.free
        HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels i)) M a E := by
  obtain ⟨e,hMP,hEq⟩ := original_wp_cusp_cutoff_relabel_iff W hRelabel n hs (Equiv.swap i k) M a E
  refine ⟨e ⁻¹' B,e.measurable hB,hMP.measure_preimage hB.nullMeasurableSet,?_⟩
  intro X hX
  exact (hEq X i).mpr (by simpa only [Equiv.swap_apply_left] using hCut (e X) hX)

end WP.V5.CuspOpening
