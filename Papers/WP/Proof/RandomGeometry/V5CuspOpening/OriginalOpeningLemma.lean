import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualO2Cutoff
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOldDelaunayRoot
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.PositiveBMZChartGeometry

/-! The original opening law, old physical height, and the energy
transport on one common pair of WP surfaces. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology
universe u v w

namespace WP.V5.CuspOpening

open WP.External WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.DenseGeometry WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.ReferenceCutModel

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- The original degree-one WP coupling uses a genuine common cutoff in the
old labeled frame and on the actual positive sample. The normalized period
and both conjugacies come from the original WP dictionaries. -/
theorem original_wp_actual_opening_cutoff_nonincreasing_area_ae :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (N : ℕ) (B : SourceBundle A hc) (hs : WP.Stable 0 (N+2))
        (W : ClassicalWPTypeSource B 0 (N+2) hs)
        (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs W F)
        (S : ClassicalBorderedTypeSource W) (L : ℝ) (hL : 0 < L)
        (BMZ : ClassicalPositiveBMZChart S hL),
      ∀ᵐ X ∂wpProbability G 0 (N+2),
        ∃ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
          let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
          let R := F.realize t
          let U := W.sourceCusps X
          let Δ := U.lift.group
          letI := U.discrete
          letI := U.free
          let ΓL := openingFoldSurfaceGroup R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le
          let l := openingFoldCoherentLift R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le
          letI := native_free_of_torsionFree _ ΓL.property.2
          letI := lift_discrete (Deck ΓL) l
          letI := lift_free (Deck ΓL) l
          (∃ Q : SL(2,ℝ),
            (Deck (B.group 0 (N+2) hs X)).map (MulAut.conj (QuotientGroup.mk Q : PSL2)).toMonoidHom =
              holonomyGroup R.geometry.atlas ∧
            (QuotientGroup.mk Q : PSL2) * (U.peripheral.generator 0 : PSL2) *
                (QuotientGroup.mk Q : PSL2)⁻¹ = (QuotientGroup.mk (openingMatrix 0) : PSL2)) ∧
          (∃ q : PSL2, ∃ η : MarkedRepresentation W.referencePeripheral (oneBoundaryLengths (N+2) L),
            S.toOriginal (oneBoundaryLengths (N+2) L) (oneBoundaryLengths_nonneg _ _ hL.le) (toModuli η) =
              openActualWPCusp D BMZ.decode X ∧
            (markedImage η).val.group = ΓL.val.group.map (MulAut.conj q).toMonoidHom) ∧
          ∀ Q : SL(2,ℝ),
            (Deck (B.group 0 (N+2) hs X)).map (MulAut.conj (QuotientGroup.mk Q : PSL2)).toMonoidHom =
              holonomyGroup R.geometry.atlas →
            ∀ (φ : OrbitSurface Δ → ℝ) (M : NNReal) (Y : ℝ),
              1 < Y → L*Y ≤ ε → LipschitzWith M φ →
              (∀ q, φ q ∈ Icc (0:ℝ) 1) →
              (∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ),
                φ (OrbitSurface.projection Δ (Q⁻¹ • openingRailPoint x y hy)) = 1) →
              HasLiftedOpeningH1Cutoff ΓL l
                (OrbitSurface.area Δ (Function.support φ))
                (weakEnergy Δ (fun q => (φ q:ℂ))+ENNReal.ofReal (C*(M:ℝ)^2*L^2*Y)) := by
  obtain ⟨ε,C,hε,hC,hOpen⟩ := original_actual_finite_degree_one_opening_h1_cutoff_nonincreasing_area
  refine ⟨ε,C,hε,hC,?_⟩
  intro N B hs W F D S L hL BMZ
  filter_upwards [old_wp_opening_leaf_period_one_ae D,
    actual_bmz_chart_group_ae_on_original_wp F D BMZ] with X hNorm hMatch
  obtain ⟨ht,a,hGroup,hRoot⟩ := hNorm
  obtain ⟨Q₀,rfl⟩ := QuotientGroup.mk_surjective a
  let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
  obtain ⟨t',ht',q,η,hη,hPositive⟩ := hMatch
  have hEq : t' = t := Subtype.ext ht'
  subst t'
  refine ⟨ht,⟨Q₀,hGroup,hRoot⟩,⟨q,η,hη,hPositive⟩,?_⟩
  let R := F.realize t
  let U := W.sourceCusps X
  let Δ := U.lift.group
  let Γ := R.cusps.lift.group
  let : DiscreteTopology Δ := U.discrete
  let : IsCancelSMul Δ ℍ := U.free
  let : DiscreteTopology Γ := R.cusps.discrete
  let : IsCancelSMul Γ ℍ := R.cusps.free
  intro Q hQ φ M Y hY hSmall hφ hRange hStrip
  let Λ := actualGroup R.geometry.atlas R.geometry.holonomy
  let e := completeLiftedConjugacy (B.group 0 (N+2) hs X) Λ U.lift R.cusps.lift
    (QuotientGroup.mk Q) hQ
  let ψ : OrbitSurface Γ → ℝ := φ ∘ e.symm
  have hProj (z : ℍ) : e (OrbitSurface.projection Δ z) = OrbitSurface.projection Γ (Q • z) :=
    completeLiftedConjugacy_projection _ _ _ _ _ hQ z
  have hIso := completeLiftedConjugacy_isometry (B.group 0 (N+2) hs X) Λ U.lift R.cusps.lift
    (QuotientGroup.mk Q) hQ
  have hMP := completeLiftedConjugacy_measurePreserving (B.group 0 (N+2) hs X) Λ U.lift R.cusps.lift
    (QuotientGroup.mk Q) hQ
  obtain ⟨hLip,_,hEnergy,hArea⟩ :=
    conjugate_original_lipschitz_cutoff Δ Γ e Q hProj hIso hMP φ hφ
  have hValues (z : OrbitSurface Γ) : ψ z ∈ Icc (0:ℝ) 1 := hRange (e.symm z)
  have hOne (y : ℝ) (hy : Y ≤ y) (hy₀ : 0 < y) (x : ℝ) :
      ψ (OrbitSurface.projection Γ (openingRailPoint x y hy₀)) = 1 := by
    have hPoint := hProj (Q⁻¹ • openingRailPoint x y hy₀)
    rw [smul_inv_smul] at hPoint
    rw [←hPoint]
    exact (congrArg φ (e.symm_apply_apply _)).trans (hStrip y hy hy₀ x)
  have hTrial := hOpen t R hL hY hSmall ψ M hLip hValues hOne
  change weakEnergy Γ (fun z => (ψ z:ℂ)) = _ at hEnergy
  change OrbitSurface.area Γ (Function.support ψ) = _ at hArea
  rw [hEnergy,hArea] at hTrial
  exact hTrial

/-- Lemma O.1 on the actual original labelled sources. The strip
condition is in the same normalized frame as the height, and the
cutoff is on the same positive WP image as the coupling law. -/
theorem original_wp_cusp_opening (hBC : ClassicalBCOldRootDelaunay) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (B : SourceBundle A hc)
        (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
        (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs W F)
        (S : ClassicalBorderedTypeSource W) (L : ℝ) (hL : 0 < L)
        (BMZ : ClassicalPositiveBMZChart S hL),
      let openCusp := openActualWPCusp D BMZ.decode
      let p := cuspVolume G 0 (N+2)/wpVolume G 0 (N+2) (oneBoundaryLengths (N+2) L)
      Measurable openCusp ∧
      (∃ R : Measure (G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L)), IsProbabilityMeasure R ∧
        oneBoundaryWPProbability G (N+2) L =
          ENNReal.ofReal p • Measure.map openCusp (wpProbability G 0 (N+2)) +
            ENNReal.ofReal (1-p) • R) ∧
      0 ≤ 1-p ∧ 1-p ≤ C*L^2 ∧
      ∃ H_Q : G.Moduli 0 (N+2) (fun _ => 0) → ℝ, Measurable H_Q ∧
        (∀ h : ℝ, 2 ≤ h → wpProbability G 0 (N+2) {X | h < H_Q X} ≤ ENNReal.ofReal (C/h^2)) ∧
        ∀ᵐ X ∂wpProbability G 0 (N+2),
          ∃ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
            let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
            let R := F.realize t
            let U := W.sourceCusps X
            let Γ := U.lift.group
            letI := U.discrete
            letI := U.free
            ∃ Q : SL(2,ℝ),
              (Deck (B.group 0 (N+2) hs X)).map (MulAut.conj (QuotientGroup.mk Q : PSL2)).toMonoidHom =
                holonomyGroup R.geometry.atlas ∧
              (QuotientGroup.mk Q : PSL2) * (U.peripheral.generator 0 : PSL2) *
                  (QuotientGroup.mk Q : PSL2)⁻¹ = (QuotientGroup.mk (openingMatrix 0) : PSL2) ∧
              ∃ ribs : Set ℍ,
                (if N = 1 then ribs = oldOpeningTriplyPuncturedRibs t.val R else
                  ∃ v ∈ oldOpeningRootVoronoiCorner t R,
                    oldOpeningRootVoronoiStem t R = {z : ℍ | z.re=v.re ∧ v.im≤z.im} ∧
                    ribs = oldOpeningLeftRibAt v ∪ oldOpeningRightRibAt v) ∧
                IsGreatest (UpperHalfPlane.im '' ribs) (H_Q X) ∧
                let ΓL := openingFoldSurfaceGroup R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le
                let l := openingFoldCoherentLift R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le
                letI := native_free_of_torsionFree _ ΓL.property.2
                letI := lift_discrete (Deck ΓL) l
                letI := lift_free (Deck ΓL) l
                ∃ q : PSL2, ∃ η : MarkedRepresentation W.referencePeripheral (oneBoundaryLengths (N+2) L),
                  S.toOriginal (oneBoundaryLengths (N+2) L) (oneBoundaryLengths_nonneg _ _ hL.le) (toModuli η) =
                    openCusp X ∧
                  (markedImage η).val.group = ΓL.val.group.map (MulAut.conj q).toMonoidHom ∧
                  ∀ (φ : OrbitSurface Γ → ℝ) (M : NNReal) (Y : ℝ),
                    max (H_Q X) 1 < Y → L*Y ≤ ε → LipschitzWith M φ →
                    (∀ q, φ q ∈ Icc (0:ℝ) 1) →
                    OrbitSurface.area Γ (Function.support φ) < ⊤ →
                    weakEnergy Γ (fun q => (φ q:ℂ)) < ⊤ →
                    (∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ),
                      φ (OrbitSurface.projection Γ (Q⁻¹ • openingRailPoint x y hy)) = 1) →
                    let a := OrbitSurface.area Γ (Function.support φ)+ENNReal.ofReal (C*L)
                    let E := weakEnergy Γ (fun q => (φ q:ℂ))+ENNReal.ofReal (C*(M:ℝ)^2*L^2*Y)
                    a < ⊤ ∧ E < ⊤ ∧ HasLiftedOpeningH1Cutoff ΓL l a E := by
  obtain ⟨ε,C_E,hε,hC_E,hOpen⟩ := original_wp_actual_opening_cutoff_nonincreasing_area_ae
    (A := A) (hc := hc)
  obtain ⟨C_H,_,hHeight⟩ := original_wp_actual_root_rib_height_tail (A:=A) (hc:=hc) hBC
  let C := max C_E (max C_H (1/16))
  have hEC : C_E ≤ C := le_max_left _ _
  have hHC : C_H ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hQC : (1:ℝ)/16 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ε,C,hε,hC_E.trans_le hEC,?_⟩
  intro N hN B hs W F D S L hL BMZ openCusp p
  obtain ⟨hLaw,hNonneg,hDefect⟩ := actual_bmz_chart_probability_mixture F D BMZ hN
  obtain ⟨H_Q,hHQ,hTail,hOld⟩ := hHeight N hN B hs W F D
  refine ⟨open_actual_wp_cusp_measurable D BMZ.decode BMZ.measurable_decode,
    hLaw,hNonneg,hDefect.trans ?_,H_Q,hHQ,?_,?_⟩
  · calc
      L^2/16 = (1/16:ℝ)*L^2 := by ring
      _ ≤ C*L^2 := mul_le_mul_of_nonneg_right hQC (sq_nonneg L)
  · intro h hh
    exact (hTail h hh).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hHC (sq_nonneg h)))
  filter_upwards [hOld,hOpen N B hs W F D S L hL BMZ] with X hOld hMatched
  obtain ⟨ht,q,hGroup,hRoot,ribs,hRibs,hGreatest⟩ := hOld
  obtain ⟨Q,rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨ht,Q,hGroup,hRoot,ribs,hRibs,hGreatest,?_⟩
  obtain ⟨ht',_,⟨q',η,hη,hPositive⟩,hCutoff⟩ := hMatched
  have hEq : ht' = ht := Subsingleton.elim _ _
  subst ht'
  refine ⟨q',η,hη,hPositive,?_⟩
  intro φ M Y hY hSmall hφ hRange hAreaFin hEnergyFin hStrip
  have hY₁ : 1 < Y := (le_max_right _ _).trans_lt hY
  have hY₀ := zero_lt_one.trans hY₁
  obtain ⟨f,gx,gy,hCont,hLocal,hValues,hPlateau,hMemLp,hGrad,hA,hE⟩ :=
    hCutoff Q hGroup φ M Y hY₁ hSmall hφ hRange hStrip
  have hCompare : C_E*(M:ℝ)^2*L^2*Y ≤ C*(M:ℝ)^2*L^2*Y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEC (sq_nonneg _)) (sq_nonneg _)) hY₀.le
  refine ⟨ENNReal.add_lt_top.mpr ⟨hAreaFin,ENNReal.ofReal_lt_top⟩,
    ENNReal.add_lt_top.mpr ⟨hEnergyFin,ENNReal.ofReal_lt_top⟩,?_⟩
  exact ⟨f,gx,gy,hCont,hLocal,hValues,hPlateau,hMemLp,hGrad,
    hA.trans (by simp),
    hE.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hCompare))⟩

end WP.V5.CuspOpening
